import Gln.GaussianModel.TensorProducts.LocalCalculus.Integrals

noncomputable section
namespace GaussianTensorProducts.Theory
open Grand.Limit Finset Loc

variable {I P : Type} {n : I → ℕ} [Fintype I] [Setting I n P] {ι κ : Type} {R : ι → ℝ} {𝒯 𝒮 : Theory R P} {U ϑ : ι → P → ℝ} {C D X Y : ι → Loc P}
  {F G : ι → P → NNReal → Loc P} {Φ : ι → Change P}

namespace Null₂
protected theorem congr (a : 𝒯.Null₂ F) (e : ∀ i, F i = G i) : 𝒯.Null₂ G := funext e ▸ a

protected theorem mul (a : 𝒯.Null₂ F) (x : 𝒯.Tame X) (y : 𝒯.Tame Y) : 𝒯.Null₂ fun i => F i * (X i).tensor (Y i) := by
  have e (a b c d : Loc P) : a.tensor b * c.tensor d = (a * c).tensor (b * d) := by simp only [tensor_eq, map_mul]; ring
  induction a with simp only [e, add_mul, sum_mul]
  | left a b => exact .left (a.mul x) (b.mul y)
  | right a b => exact .right (a.mul x) (b.mul y)
  | apart a b => exact .apart (a.mul_right x) (b.mul_right y)
  | add _ _ a b => exact (a x y).add (b x y)
  | sum_finset b _ h => exact .sum_finset b (h (x.comp _) (y.comp _))

protected theorem sub (a : 𝒯.Null₂ F) (b : 𝒯.Null₂ G) : 𝒯.Null₂ fun i => F i - G i :=
  (a.add (b.mul .one Tame.one.neg)).congr fun _ => by simp only [tensor_eq, map_neg, map_one]; ring

protected theorem comp (a : 𝒯.Null₂ F) (e : κ → ι) : (𝒯.comp e).Null₂ fun k => F (e k) := by
  induction a generalizing κ with
  | left a b => exact .left (a.comp e) (b.comp e)
  | right a b => exact .right (a.comp e) (b.comp e)
  | apart a b => exact .apart (a.comp e) (b.comp e)
  | add _ _ a b => exact (a e).add (b e)
  | @sum_finset _ _ _ _ s _ b _ h => exact .sum_finset (b.comp e) (h fun x : Σ k, s (e k) => ⟨e x.1, x.2⟩)

theorem carry (a : 𝒯.Null₂ F) (k : 𝒯.Carries 𝒮 Φ) : 𝒮.Null₂ fun i => (Φ i).loc₂ (F i) := by
  induction a with simp only [map_add, map_sum, Change.loc₂_tensor]
  | left a b => exact .left (a.carry k) (b.carry k)
  | right a b => exact .right (a.carry k) (b.carry k)
  | apart a b => exact .apart (a.carry k) (b.carry k)
  | add _ _ a b => exact (a k).add (b k)
  | sum_finset b _ h => exact .sum_finset b (h (k.comp Sigma.fst))

theorem contract (a : 𝒯.Null₂ F) (L : ι → Loc P →+ Loc P) (linear : ∀ i X η, Step X → L i (X * poly η) = L i X * poly η)
    (lives : ∀ {κ : Type} (e : κ → ι) {S X}, (𝒯.comp e).Lives S X → (𝒯.comp e).Lives S fun k => L (e k) (X k))
    (null : ∀ {κ : Type} (e : κ → ι) {X}, (𝒯.comp e).Null X → (𝒯.comp e).Null fun k => L (e k) (X k)) :
    𝒯.Null fun i p s => L i (fun q t => F i q t p s) p s := by
  have e {ι : Type} {R : ι → ℝ} {𝒯 : Theory R P} {L : ι → Loc P →+ Loc P} (l : ∀ i X η, Step X → L i (X * poly η) = L i X * poly η) {X Y : ι → Loc P}
      (x : 𝒯.Tame X) (i) : L i (X i) * Y i = fun p s => L i (fun q t => (X i).tensor (Y i) q t p s) p s :=
    funext₂ fun p s => (congrFun₂ (l i _ (Y i p s) (x.step i)) p s).symm
  induction a with
  | left a b => exact ((null id a).mul b).congr (e linear a.tame)
  | right a b => exact (b.mul_left (lives id (.of_tame (S := fun _ => .univ) a (by simp))).tame).congr (e linear a)
  | apart a b => exact (((lives id a).mul b).null fun _ _ _ h => h.2 h.1).congr (e linear a.tame)
  | add _ _ a b => exact ((a L linear lives null).add (b L linear lives null)).congr fun i => funext₂ fun p s => (congrFun₂ (map_add (L i) _ _) p s).symm
  | @sum_finset _ _ _ _ t F b _ h =>
    refine (Null.sum_finset (X := fun i a p s => L i (fun q t => F i a q t p s) p s) b
      (h (L ·.1) (linear ·.1) (fun e => lives (Sigma.fst ∘ e)) fun e => null (Sigma.fst ∘ e))).congr fun i => funext₂ fun p s => ?_
    have := congrFun₂ (map_sum (L i) (fun a q t => F i a q t p s) (t i)) p s
    simpa only [sum_fn] using this.symm

end Null₂

namespace IsTest
theorem carry (a : 𝒯.IsTest ϑ X) (k : 𝒯.Carries 𝒮 Φ) (z : ∀ i, (Φ i).low = 0 := by exact fun _ => rfl) :
    𝒮.IsTest (fun i => (Φ i).top (ϑ i)) fun i => (Φ i).loc (X i) :=
  have e (i U) := (Φ i).loc_cut' U (z i)
  ⟨k.keeps.slim a.slim, fun i => (Φ i).step (a.step i), by simpa only [map_mul, e] using a.tame.carry k,
    by simpa only [map_sub, map_mul, Change.loc₂_tensor, e] using a.hidden.carry k⟩

theorem move (a : 𝒯.IsTest ϑ X) (k : 𝒯.Carries 𝒯 Φ) (r : ∀ i, (Φ i).ring = .id _ := by exact fun _ => rfl) (f : ∀ i, (Φ i).place = id := by exact fun _ => rfl) :
    𝒯.Null fun i => (Φ i).loc (cut (ϑ i)) * cut (ϑ i) * ((Φ i).loc (X i) - X i) := by
  have l (i X η) : (Φ i).loc (X * poly η) = (Φ i).loc X * poly η := by rw [map_mul, Change.loc_poly, r]; rfl
  refine (a.hidden.contract (fun i => (Φ i).loc.toAddMonoidHom) (fun _ _ _ _ => l ..) (fun e _ _ x => ?_)
    fun e _ x => x.carry (k.comp e)).congr fun i => ?_
  · simpa only [f] using! x.carry (k.comp e)
  ext p s
  change (Φ i).loc (cut (ϑ i) * X i * poly (cut (ϑ i) p s) - cut (ϑ i) * poly (cut (ϑ i) p s * X i p s)) p s = _
  rw [map_sub, l, l, map_mul (Φ i).loc]
  simp only [Pi.mul_apply, Pi.sub_apply, poly_apply]; ring
end IsTest

end GaussianTensorProducts.Theory
