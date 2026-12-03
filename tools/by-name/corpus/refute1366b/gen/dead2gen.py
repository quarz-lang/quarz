import sys
D=sys.argv[1].rstrip('/') + '/'
pre='''class Hd
  var @f: Float = 0.5
  var @n: Int? = nil
  def f -> Float = @f
  def f=(v: Float) -> Float = @f = v
  def n -> Int? = @n
  def n=(v: Int?) -> Int? = @n = v
  def a -> Array[Int] = [1]
  def [](k: Int) -> Float = @f
  def []=(k: Int, v: Float) -> Float = @f = v
  def hi -> String = "hi"
  def me -> Hd = self
  def opt -> Hd? = self
  def two(x: Int, y: String = "d", *, k: Int = 0) -> Int = x
  def blk(&b: (Int) -> Int) -> Int = b.call(1)
  def +(o: Hd) -> Hd = self
end
def mk(i: Int) -> Hd? = i > 0 ? Hd.new : nil
def nilv -> Nil = nil
def one -> Int = 1
'''
stmts=['p d&.hi','p d&.hi&.size','p d&.me&.hi','p d&.opt&.hi','p d&.a&.map { |q| q + 1 }','p d&.a&.map(&:to_s)','p d&.two(one + 1, "s" + "t", k: one * 2)','p d&.blk { |q| q + one }','p d&.[](0)','d&.f = 1.5','d&.f ||= 1.5','d&.n ||= 1','d&.f += 1.5','d&.f *= 2','p d&.f&.round','p d&.f.to_s','p(d&.hi || "dflt")','p((d&.hi).nil?)','p "#{d&.hi}"','x = d&.me;;p x&.hi','p d&.:hi','p [d].map { |q| q&.hi }','p [d].map(&:nil?)','p [d, d].compact.map { |q| q.hi }','p [d, d].compact.map(&:hi)','p d&.me&.me&.f&.+(1.5)','p d&.then { |q| q.hi }','p d&.tap { |q| p q.hi }','p d&.is_a?(Hd)','p d&.to_s','p d&.inspect','p d&.nil?','p(d&.hi == "hi")','p(d&.f.nil? ? 1 : 2)','p d.to_s','p d.inspect','p(d == nil)','p d.nil?','p "#{d}"','p [d]','p(d || Hd.new).hi','p (d && d.hi)','p(d && d.a.map { |q| q + 1 })','p(d && d.blk { |q| q + one })','p(d && d.two(one))','p(d && d + d)','p(d && d.f + 1)','p(d && d[0])','p(d ? d.hi : "none")','p(d.nil? ? "none" : d.hi)','p(d.nil? ? "none" : d.a.map { |q| q + 1 })','if d;;p d.a.map { |q| q + 1 };;end','unless d.nil?;;p d.blk { |q| q + 1 };;end','case d;;when Hd then p d.a.map { |q| q + 1 };;else p "n";;end','case d;;in Hd then p d.hi;;in nil then p "n";;end','p(d.is_a?(Hd) && d.a.map(&:to_s))','p d.try { |q| q.hi } rescue p 0','y = d;;p y&.hi;;p y&.a&.map { |q| q * 2 }','l = -> { d&.hi };;p l.call','l = -> { d && d.a.map { |q| q + 1 } };;p l.call','[1].each { |z| p d&.hi }','[1].each { |z| p(d && d.a.map { |q| q + z }) }','p d&.a&.each_with_index&.map { |q, i| q + i }','p d&.a&.reduce(0) { |s, q| s + q }','p d&.a&.select(&:zero?)&.size','d&.a&.each { |q| p q };;p 1','p d&.hi&.then { |s| s + "!" }','p(d&.f.to_s + d&.hi.to_s)']
ctxs={
 'nilq':'d = mk(0)\nif d.nil?\n@S\nend\np "done"\n',
 'ret':'def fn(d: Hd?) -> Int\n  return 0 unless d.nil?\n@S\n  1\nend\np fn(nil)\np fn(Hd.new)\n',
 'eqnil':'d = mk(0)\nif d == nil\n@S\nend\np "done"\n',
 'nild':'d = nil\n@S0\np "done"\n',
 'els':'d = mk(0)\nif d\n  p d.hi\nelse\n@S\nend\np "done"\n',
 'live':'d = mk(1)\n@S0\nd = mk(0)\n@S0\np "done"\n',
}
names=[]
for cn,c in ctxs.items():
    for i,s in enumerate(stmts):
        body='\n'.join('  '+l for l in s.split(';;'))
        body0='\n'.join(l for l in s.split(';;'))
        fn=D+f'{cn}_{i:02d}.qz'
        open(fn,'w').write(pre+c.replace('@S0',body0).replace('@S',body)); names.append(fn)
print('\n'.join(names))
