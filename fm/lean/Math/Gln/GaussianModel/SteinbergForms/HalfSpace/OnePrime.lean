import Gln.GaussianModel.SteinbergRankThree.ArithmeticGroup.Datum
namespace SteinbergForms

class Ell where
  [three : SteinbergRankThree.Datum]

attribute [instance_reducible, instance] Ell.three
export SteinbergRankThree.Datum (ℓ)

end SteinbergForms
