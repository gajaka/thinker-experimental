"""Additional data variants; expectations never enter the engine input."""
from thinker.goal_analysis import region_identity


def affine_request(bound='5', goal='verify'):
    # A transparent synthetic control, not an Alsomitra checkpoint.
    data=dict(domain=dict(x=['0','1'],y=['-1','1']), properties=dict(test=dict(bounds=[])),
        anchor_x='0', rows=[], metric_directions=dict(error='min',success='max'), binding=None)
    data['binding']=dict(model=dict(kind='affine',coefficients=dict(x='2',y='-3'),bias='0'),
        postcondition=dict(kind='output-upper-bound',bound=bound), arithmetic='exact-real',
        coordinates=['x','y'],region_sha256=region_identity(data,'test'))
    return dict(version=1,origin=dict(kind='authored-control',description='Exact real affine function 2*x-3*y on [0,1] x [-1,1].'),
                data=data,goal=dict(kind=goal,property='test',policy=None))
