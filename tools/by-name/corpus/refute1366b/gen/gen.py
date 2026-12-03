import sys,os
D=sys.argv[1].rstrip('/') + '/'
common='''class V
  var @n: Int = 1
  def n -> Int = @n
  def n=(v: Int) -> Int = @n = v
  def +(o: V) -> V = V.mk(@n + o.n)
  def +(o: Int) -> V = V.mk(@n + o)
  def -(o: V) -> V = V.mk(@n - o.n)
  def *(o: Int) -> V = V.mk(@n * o)
  def <(o: V) -> Bool = @n < o.n
  override def ==(o: Object) -> Bool = o.is_a?(V) && @n == o.n
  def -@ -> V = V.mk(0 - @n)
  def [](i: Int) -> Int = @n + i
  def call(i: Int) -> Int = @n * i
  def <<(o: Int) -> V = V.mk(@n + o)
  def each(&b: (Int) -> Void) -> Void
    yield @n
  end
  def self.mk(n: Int) -> V
    r = V.new
    r.n = n
    r
  end
  override def to_s -> String = "V(#{@n})"
  override def inspect -> String = "V(#{@n})"
end
class H
  var @i: Int = 10
  var @f: Float = 0.5
  var @u: Int | Float = 1
  var @s: String = "s"
  var @v: V = V.new
  var @n: Int? = nil
  var @o: Object = 1
  def i -> Int = @i
  def i=(v: Int) -> Int = @i = v
  def f -> Float = @f
  def f=(v: Float) -> Float = @f = v
  def u -> Int | Float = @u
  def u=(v: Int | Float) -> Int | Float = @u = v
  def s -> String = @s
  def s=(v: String) -> String = @s = v
  def v -> V = @v
  def v=(x: V) -> V = @v = x
  def n -> Int? = @n
  def n=(v: Int?) -> Int? = @n = v
  def [](k: Int) -> Float = @f
  def []=(k: Int, v: Float) -> Float = @f = v
  def [](k: String) -> Int = @i
  def []=(k: String, v: Int) -> Int = @i = v
  def [](a: Int, b: Int) -> Float = @f
  def []=(a: Int, b: Int, v: Float) -> Float = @f = v
end
h = H.new
hs = [H.new]
'''
kinds={
 'IF':('Array[Int] | Array[Float]','[3, 2]','[1.5]'),
 'SY':('Array[String] | Array[Symbol]','["ab"]','[:cd]'),
 'SI':('Array[String] | Array[Int]','["ab"]','[7]'),
 'VI':('Array[V] | Array[Int]','[V.new]','[7]'),
 'AA':('Array[Array[Int]] | Array[String]','[[1, 2]]','["xy"]'),
 'IB':('Array[Int] | Array[Integer]','[3]','[2 ** 70]'),
 'AIS':('Array[Array[Int]] | Array[Array[String]]','[[1, 2]]','[["a", "b"]]'),
 'HH':('Array[Hash[String, Int]] | Array[Hash[Int, String]]','[{"a" => 1}]','[{1 => "a"}]'),
 'TD':('Array[Time] | Array[Duration]','[Time.at(50)]','[3.seconds]'),
 'BS':('Array[Bytes] | Array[String]','["ab".to_bytes]','["cd"]'),
 'RS':('Array[Regexp] | Array[String]','[/b/]','["b"]'),
 'NF':('Array[Int?] | Array[Float]','[3, nil]','[1.5]'),
}
def emit(name,kind,body,extra=''):
    t,a,b=kinds[kind]
    src=common+extra+f'def u(i: Int) -> {t} = i > 0 ? {a} : {b}\n'
    lines=body.strip().split(';;')
    for i in (0,1):
        src+=f'u({i}).each do |x|\n'+''.join('  '+l.strip()+'\n' for l in lines)+'end\n'
    fn=D+f'{name}_{kind}.qz'
    open(fn,'w').write(src); print(fn)
def each(name,kind,stmts,extra=''):
    for i,st in enumerate(stmts):
        emit(f'{name}{i:02d}',kind,st,extra)
exec(open(sys.argv[2]).read())
