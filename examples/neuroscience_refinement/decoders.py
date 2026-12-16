"""Fixed regularized decoders; model fitting never receives final test trials."""
import numpy as np
from scipy.optimize import minimize, check_grad
from scipy.special import expit

LAMBDAS = (0.01, 0.1, 1.0)
SPECS = [('clipped_50', .05, 1, False), ('clipped_100', .1, 1, False),
         ('clipped_250', .25, 1, False), ('ridge_count_100', .1, 1, True),
         ('ridge_count_250', .25, 1, True), ('ridge_time5_100', .1, 5, True),
         ('ridge_time5_250', .25, 5, True), ('ridge_time10_250', .25, 10, True)]


def objective(beta, x, y, regularization):
    s = beta[0]+x@beta[1:]
    loss = np.mean(np.logaddexp(0, s)-y*s)+regularization/2*np.dot(beta[1:], beta[1:])
    residual = expit(s)-y
    gradient = np.r_[residual.mean(), x.T@residual/len(y)+regularization*beta[1:]]
    return float(loss), gradient


def fit(x, y, regularization):
    mu=x.mean(axis=0);sd=x.std(axis=0);sd=np.where(sd>1e-12,sd,1)
    z=(x-mu)/sd
    out=minimize(lambda b:objective(b,z,y,regularization),np.zeros(x.shape[1]+1),
                 jac=True,method='L-BFGS-B',options=dict(maxiter=2000,ftol=1e-13,gtol=1e-9))
    gradient=float(np.max(np.abs(objective(out.x,z,y,regularization)[1])))
    assert out.success and gradient<1e-5,(out.message,gradient)
    return dict(mean=mu.tolist(),scale=sd.tolist(),beta=out.x.tolist(),
                regularization=regularization,objective=float(out.fun),max_gradient=gradient)


def logits(model,x):
    b=np.array(model['beta']);z=(x-np.array(model['mean']))/np.array(model['scale'])
    return b[0]+z@b[1:]


def train_select(features):
    """Input shape [fitting trials, two paired epochs, feature dimension]."""
    assert len(features)==384
    labels=np.tile([0.,1.],len(features))
    scores=[]
    for regularization in LAMBDAS:
        losses=[]
        for stop in (192,288):
            x=features[:stop].reshape(-1,features.shape[-1]);y=labels[:2*stop]
            model=fit(x,y,regularization)
            valid=features[stop:stop+96].reshape(-1,features.shape[-1]);t=labels[2*stop:2*(stop+96)]
            s=logits(model,valid);losses.append(float(np.mean(np.logaddexp(0,s)-t*s)))
        scores.append(dict(regularization=regularization,fold_log_loss=losses,mean_log_loss=float(np.mean(losses))))
    best=min(scores,key=lambda r:(r['mean_log_loss'],-r['regularization']))
    model=fit(features.reshape(-1,features.shape[-1]),labels,best['regularization'])
    model['selection']=scores
    return model


def features(spikes,onsets,width,bins):
    out=np.empty((len(onsets),2,bins),dtype=np.int64)
    for i,on in enumerate(onsets):
        for world,start in enumerate((on-width,on)):
            edges=np.linspace(start,start+width,bins+1)
            # Keep endpoints bit-identical to the total-count comparison.
            edges[0]=on-width if world==0 else on
            edges[-1]=on if world==0 else on+width
            out[i,world]=np.diff(np.searchsorted(spikes,edges,side='left'))
            assert int(out[i,world].sum())==int(np.searchsorted(spikes,edges[-1],side='left')-
                                              np.searchsorted(spikes,edges[0],side='left'))
    return out


def self_check():
    x=np.array([[0.,1.],[2.,0.],[-1.,3.],[1.,-2.]])
    y=np.array([0.,1.,1.,0.]);b=np.array([.2,-.1,.3]);lam=.1
    error=float(check_grad(lambda v:objective(v,x,y,lam)[0],lambda v:objective(v,x,y,lam)[1],b))
    assert error<1e-6
    m=fit(x,y,lam);assert np.isfinite(logits(m,x)).all()
    # Boundary fixture: half-open bins; no double counting an interior spike.
    # Dyadic values are exact in binary64; decimal0.15 is not the same bit
    # pattern as a linspace midpoint of0.1 and0.2. Real data use stored floats.
    f=features(np.array([0.,.0625,.125,.1875,.25,.3125]),np.array([.125]),.125,2)
    assert f.tolist()==[[[1,1],[1,1]]],f.tolist()
    return dict(gradient_error=error,boundary_counts=f.tolist(),status='PASS')
