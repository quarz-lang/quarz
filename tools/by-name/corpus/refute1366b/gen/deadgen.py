import sys
import os
D=sys.argv[1].rstrip('/') + '/'
pre='''class Hd
  var @f: Float = 0.5
  var @n: Int? = nil
  var @a: Array[Int] = [1]
  def f -> Float = @f
  def f=(v: Float) -> Float = @f = v
  def n -> Int? = @n
  def n=(v: Int?) -> Int? = @n = v
  def a -> Array[Int] = @a
  def [](k: Int) -> Float = @f
  def []=(k: Int, v: Float) -> Float = @f = v
  def hi -> String = "hi"
end
def mk(i: Int) -> Hd? = i > 0 ? Hd.new : nil
def nilv -> Nil = nil
def boom -> Nothing = raise "boom"
'''
# dead statement templates using `d` (a dead receiver) 
stmts=['d.f += 1.5','d.f ||= 1.5','d.n ||= 1','d.n &&= 1','d[0] += 1.5','d[0] = 1.5','d.f = 2.5','p d.hi','p d.:hi','p [d].map(&:hi)','p(!d)','p(d != d)','p(d == d)','p "#{d}"','p "#{d.hi}"','p d&.hi','p d.a[0]','p d.a.map { |q| q + 1 }','p d.a.map(&:to_s)','p(-d.f)','p(d.f + 1)','p(d.f < 1)','x = d.f;;x += 1;;p x','a, b = d.f, d.hi;;p a','p d.hi.size.to_s.size','p(d.f.to_s % 1)','p("%s" % d)','p("%s" % d.f)','d.a.each { |q| p q + 1 }','p d.f.then { |q| q + 1 }','p(d.hi + "x" * 2)','p d.hi.:size.call','p d.is_a?(Hd)','p d.nil?','case d;;when Hd then p 1;;else p 2;;end','p(d.f..d.f)','p d[0]','p(d.f && d.hi)','p(d.f || d.hi)','d.f **= 2','d.a[0] += 1','d&.f += 1.5','p d.respond_to?(:hi)','y = d;;y.f += 1.5','[1].each { |q| d.f += q };;p 1','[1].each { |q| p d.hi + q.to_s }','z = [d.hi, d.f];;p z','p({d.hi => d.f})','p d.hi =~ /h/','p(d.f <=> 1.5)','yy = d.f > 1 ? d.hi : d.f;;p yy']
ctxs={
 'narrownil':'d = mk(0)\nif d.nil?\n@S\nend\np "done"\n',
 'narrownil2':'d = nilv\nif d\n@S\nend\np "done"\n',
 'afterret':'def fn(d: Hd) -> Int\n  return 1\n@S\n  2\nend\np fn(Hd.new)\n',
 'afterraise':'def fn(d: Hd) -> Int\n  begin\n    raise "x"\n@S\n  rescue => e\n    p e.message\n  end\n  2\nend\np fn(Hd.new)\n',
 'whilefalse':'d = Hd.new\nwhile false\n@S\nend\np "done"\n',
 'iffalse':'d = Hd.new\nif false\n@S\nend\np "done"\n',
 'nothing':'def fn -> Int\n  d = boom\n@S\n  2\nend\nbegin\n  fn\nrescue => e\n  p e.message\nend\n',
 'andnil':'d = mk(0)\nd.nil? && begin\n@S\n  true\nend\nd2 = nilv\nd2 && d2.hi\np "done"\n',
 'afterbreak':'d = Hd.new\n[1].each do |q|\n  next\n@S\nend\nloop do\n  break\n@S\nend\np "done"\n',
 'isanarrow':'d: Hd | Int = 3\nif d.is_a?(Hd) && d.is_a?(Int)\n@S\nend\np "done"\n',
}
names=[]
for cn,c in ctxs.items():
    for i,s in enumerate(stmts):
        body='\n'.join('  '+l for l in s.split(';;'))
        fn=D+f'{cn}_{i:02d}.qz'
        open(fn,'w').write(pre+c.replace('@S',body)); names.append(fn)
print('\n'.join(names))
