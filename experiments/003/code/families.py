import networkx as nx, sys
def attach(G,k):
    for i in range(k): G.add_edges_from([('z',f'x{i}'),('z',f'y{i}'),(f'x{i}',f'y{i}')])
    return G
def A(n): G=nx.complete_graph(['z','a','b','c']); return attach(G,(n-4)//2)
def B(n): G=nx.Graph([('z','a')]+[('z',f'l{i}') for i in range(4)]+[('a',f'l{i}') for i in range(4)]); return attach(G,(n-6)//2)
def C(n): G=nx.Graph([('z','a'),('z','b'),('a','b')]+[(p,q) for p in 'auvw' for q in 'auvw' if p<q]); return attach(G,(n-6)//2)
def D(n): G=nx.Graph([('z','a'),('z','b'),('z','c'),('a','b'),('a','u'),('a','v'),('c','u'),('c','v'),('u','v')]); return attach(G,(n-6)//2)
def J(): G=nx.Graph(); [G.add_edges_from([(f'v{i}',f'v{(i+1)%5}'),(f'x{i}',f'v{i}'),(f'x{i}',f'v{(i+1)%5}')]) for i in range(5)]; return G
n=int(sys.argv[1]); fams={'A':A(n),'B':B(n),'C':C(n),'D':D(n)}
if n==10: fams['J']=J()
for k,G in fams.items():
    assert G.number_of_nodes()==n and G.number_of_edges()==3*n//2, (k,G.number_of_nodes(),G.number_of_edges())
    print(k, nx.to_graph6_bytes(nx.convert_node_labels_to_integers(G),header=False).decode().strip())
