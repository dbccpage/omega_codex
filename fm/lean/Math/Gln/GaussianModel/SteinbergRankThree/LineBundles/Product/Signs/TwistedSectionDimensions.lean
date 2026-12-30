import Gln.GaussianModel.SteinbergRankThree.LineBundles.Product.TestIdeals.Defs
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Product.Permutation.Main

noncomputable section
namespace SteinbergRankThree.Bundles.Twist
open GaussianFoundations Maass RankTwoForms Half Lam Equiv

variable [Datum] [TatePeriod] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] (τ : Twist K) (g : Perm Site)

theorem apart_square : Apart (labelOf (A := Empty) Empty.elim fun k => (τ.torus k).copy g)
  | .inr _, .inr _, n => (Set.disjoint_image_of_injective g.injective (τ.exists_tori.choose_spec.1 fun e => n (congrArg _ e))).mono
    ((τ.torus _).allSites_copy g).subset ((τ.torus _).allSites_copy g).subset

@[reducible] def square : τ.Setup (.pi _ (τ.apart_square g)) Unit := ⟨fun _ => .y, fun _ => g, Subsingleton.pairwise, fun _ => by
  rw [(τ.apart_square g).allSites_pi, Set.disjoint_iUnion_right]
  exact fun | .inr k => (Set.disjoint_image_of_injective g.injective (τ.exists_tori.choose_spec.2 k)).mono_right ((τ.torus k).allSites_copy g).subset⟩

def squareLat (n c : ℕ) := (τ.square g).lat ((polar _ _).cocycle 1 ^ (n + 1)) ((polar _ _).weight 1 ^ (n + 1)) (.single () c)

def hilbert (n c : ℕ) : ℝ := rlen (τ.squareLat 1 n c) (deep 1 (τ.squareLat 1 n c))

theorem realRelLength_squareLat_eq_hilbert (n c) : rlen (τ.squareLat g n c) (deep 1 (τ.squareLat g n c)) = τ.hilbert n c := by
  have h := IsCopy.pt (g := g) (.refl _) (.refl _) (τ.apart_square 1) (τ.apart_square g) (·.elim) fun k => .copies (τ.torus k) fun _ _ => rfl
  have e : h.equiv.lat (τ.squareLat 1 n c) = τ.squareLat g n c := by
    rw [squareLat, Setup.Matches.lat_lat h (u := .refl _) (X' := τ.square g) ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩, Finsupp.mapDomain_single, map_pow, map_pow]
    rw [show Map.pull (Equiv.refl Empty) (Equiv.refl (Fin 2)) = .id by
      unfold Map.pull Map.id; congr 1
      exacts [MonoidHom.ext fun _ => ProductGroup.ext nofun fun _ => rfl, funext fun _ => Pt.ext nofun fun _ => rfl, funext fun _ => Tr.ext nofun fun _ => rfl]]; rfl
  rw [← e, ← h.equiv.lat_deep, h.equiv.realRelLength_perm_lat, hilbert]

def HasDegree : Prop := ∃ a > (0 : ℝ), ∃ b, ∀ n c, τ.hilbert n c = τ.hilbert n 0 + c * (a * n + b)

end SteinbergRankThree.Bundles.Twist
