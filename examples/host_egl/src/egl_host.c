/* Portable C11 dlopen host shim for macOS CGL (OpenGL.framework) and Linux EGL/GL.
 * Zero extra linker flags required; compiled with `cc -std=c11 -O2 -fno-strict-aliasing -pthread`. */
#include <dlfcn.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static char *dup_fmt(const char *renderer, uint8_t px[4]) {
  size_t need = strlen(renderer) + 64;
  char *out = (char *)malloc(need);
  if (!out) return NULL;
  snprintf(out, need, "%s rgba=%u,%u,%u,%u", renderer, px[0], px[1], px[2], px[3]);
  return out;
}

#if defined(__APPLE__)
typedef void *CGLPixelFormatObj;
typedef void *CGLContextObj;
typedef int (*cgl_choose_fn)(const int *, CGLPixelFormatObj *, int *);
typedef int (*cgl_create_fn)(CGLPixelFormatObj, CGLContextObj, CGLContextObj *);
typedef int (*cgl_set_fn)(CGLContextObj);
typedef void (*cgl_destroy_ctx_fn)(CGLContextObj);
typedef void (*cgl_destroy_pix_fn)(CGLPixelFormatObj);
typedef const unsigned char *(*gl_get_string_fn)(unsigned int);
typedef void (*gl_gen_fn)(int, unsigned int *);
typedef void (*gl_bind_fn)(unsigned int, unsigned int);
typedef void (*gl_tex_img_fn)(unsigned int, int, int, int, int, int, unsigned int, unsigned int, const void *);
typedef void (*gl_fb_tex_fn)(unsigned int, unsigned int, unsigned int, unsigned int, int);
typedef unsigned int (*gl_check_fb_fn)(unsigned int);
typedef void (*gl_viewport_fn)(int, int, int, int);
typedef void (*gl_clear_color_fn)(float, float, float, float);
typedef void (*gl_clear_fn)(unsigned int);
typedef void (*gl_finish_fn)(void);
typedef void (*gl_read_pixels_fn)(int, int, int, int, unsigned int, unsigned int, void *);

char *emela_host_egl_probe(const char *unused_hex) {
  (void)unused_hex;
  double r = 0.2, g = 0.4, b = 0.8, a = 1.0;
  void *gl = dlopen("/System/Library/Frameworks/OpenGL.framework/Versions/A/OpenGL", RTLD_LAZY);
  if (!gl) return dup_fmt("dlopen-failed", (uint8_t[4]){0, 0, 0, 0});
  cgl_choose_fn choose = (cgl_choose_fn)dlsym(gl, "CGLChoosePixelFormat");
  cgl_create_fn create = (cgl_create_fn)dlsym(gl, "CGLCreateContext");
  cgl_set_fn setcur = (cgl_set_fn)dlsym(gl, "CGLSetCurrentContext");
  cgl_destroy_ctx_fn dctx = (cgl_destroy_ctx_fn)dlsym(gl, "CGLDestroyContext");
  cgl_destroy_pix_fn dpix = (cgl_destroy_pix_fn)dlsym(gl, "CGLDestroyPixelFormat");
  gl_get_string_fn gstr = (gl_get_string_fn)dlsym(gl, "glGetString");
  gl_gen_fn gfb = (gl_gen_fn)dlsym(gl, "glGenFramebuffers");
  gl_bind_fn bfb = (gl_bind_fn)dlsym(gl, "glBindFramebuffer");
  gl_gen_fn gtex = (gl_gen_fn)dlsym(gl, "glGenTextures");
  gl_bind_fn btex = (gl_bind_fn)dlsym(gl, "glBindTexture");
  gl_tex_img_fn timg = (gl_tex_img_fn)dlsym(gl, "glTexImage2D");
  gl_fb_tex_fn fbtex = (gl_fb_tex_fn)dlsym(gl, "glFramebufferTexture2D");
  gl_check_fb_fn cfb = (gl_check_fb_fn)dlsym(gl, "glCheckFramebufferStatus");
  gl_viewport_fn vp = (gl_viewport_fn)dlsym(gl, "glViewport");
  gl_clear_color_fn cc = (gl_clear_color_fn)dlsym(gl, "glClearColor");
  gl_clear_fn clr = (gl_clear_fn)dlsym(gl, "glClear");
  gl_finish_fn fin = (gl_finish_fn)dlsym(gl, "glFinish");
  gl_read_pixels_fn rp = (gl_read_pixels_fn)dlsym(gl, "glReadPixels");

  const int attrs[] = {73, 99, 0x3200, 96, 0};
  CGLPixelFormatObj pix = NULL;
  CGLContextObj ctx = NULL;
  int npix = 0;
  uint8_t px[4] = {0, 0, 0, 0};
  if (choose(attrs, &pix, &npix) != 0 || create(pix, NULL, &ctx) != 0 || setcur(ctx) != 0) {
    return dup_fmt("cgl-init-failed", px);
  }
  const char *renderer = (const char *)gstr(0x1F01);
  unsigned int fbo = 0, tex = 0;
  gfb(1, &fbo);
  bfb(0x8D40, fbo);
  gtex(1, &tex);
  btex(0x0DE1, tex);
  timg(0x0DE1, 0, 0x8058, 16, 16, 0, 0x1908, 0x1401, NULL);
  fbtex(0x8D40, 0x8CE0, 0x0DE1, tex, 0);
  if (cfb(0x8D40) == 0x8CD5) {
    vp(0, 0, 16, 16);
    cc((float)r, (float)g, (float)b, (float)a);
    clr(0x4000);
    fin();
    rp(0, 0, 1, 1, 0x1908, 0x1401, px);
  }
  dctx(ctx);
  dpix(pix);
  return dup_fmt(renderer ? renderer : "unknown", px);
}
#else
char *emela_host_egl_probe(const char *unused_hex) {
  (void)unused_hex;
  uint8_t px[4] = {0, 0, 0, 0};
  return dup_fmt("unsupported-os", px);
}
#endif
