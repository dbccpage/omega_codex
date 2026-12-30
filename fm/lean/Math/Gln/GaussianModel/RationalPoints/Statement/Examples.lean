import Gln.GaussianModel.RationalPoints.Statement.Theorems

namespace GaussianFoundations.Points

def IsExample (L : Lin) [World L] : Prop := ∃ (_ : Sheaves L) (_ : Places L) (_ : Integers.Large L) (k : Type) (_ : Field k) (_ : Ground k)
  (_ : CharZero k) (_ : Module k L.M) (_ : Scalars k L) (Θ : Integers.Theta L) (Z : Flow) (N : Integers.Cover Θ Z), Z.Lie ∧ N.field = Θ.field

def ExampleExists : Prop := ∃ (L : Lin) (_ : World L), IsExample L

def HardExampleExists : Prop := ∃ (L : Lin) (_ : World L), IsExample L ∧ Hard L

end GaussianFoundations.Points
