// The service the acceptance program's subrequests go to (P1, P4).
export default {
  fetch() {
    return new Response("pong");
  },
};
