import Gln.GaussianModel.RankTwo.SecondReduction.TwoPrimes.ValuationExtension.Models.ClassBound
import Gln.GaussianModel.RankTwo.Descent.DirectImage.ModelSpecialisation

noncomputable section
namespace RankTwoForms.Descent
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology Equiv Image Surf
variable {Ω : Lin} [Tensor Ω] [Complete Ω] {S : GenericSurface Ω} {K F : Coeff S} (σ : F.Hom K) {R T : Set Site} (s : Retraction σ.emb R)

private theorem avoids {L L' : Lin} [Sited L] [Sited L'] {u} {X : L.Sub Unit} (σ : SitedFieldEmbedding L L') : Sites.Avoids u X → Sites.Avoids u (σ X) :=
  fun ⟨T, n, o⟩ => ⟨T, n, σ.on o⟩

section
variable {A : Ω.Sub Unit} {Z : (Fun K.k).Sub Unit} (o : On Rᶜ A)
include o

theorem retract_fn : s.onFun (fn S K.f A) = fn S F.f A := by rw [fn, ← Fun.map_map σ.comm, s.onFun.fixes (by simpa)]

theorem retract_indep (z : On Rᶜ Z) (i : Indep Z (fn S K.f A)) :
    s.onFun (Z ⊓ fn S K.f A) = s.onFun Z ⊓ fn S F.f A ∧ s.onFun (Z ⊔ fn S K.f A) = s.onFun Z ⊔ fn S F.f A := by
  rw [fn, ← Fun.map_map σ.comm] at i ⊢
  exact ⟨s.onFun.map_inf z (by simpa) i, s.onFun.map_sup z (by simpa) i⟩

end

namespace Presented
variable {Y : Presented K.k S} {Y' : Presented F.k S} {P : K.k.Sub Unit → Ω.Sub Unit → ℝ → Prop} {P' : F.k.Sub Unit → Ω.Sub Unit → ℝ → Prop}

def Symmetric {k : Lin} [Tensor k] (Y : Presented k S) (P : k.Sub Unit → Ω.Sub Unit → ℝ → Prop) : Prop :=
  ∀ J A δ (g : Perm Site), P J A δ → (∀ s ∈ Y.sites, g s = s) → P (perm g J) (perm g A) δ

namespace Copy
variable {X : Sys (Fun K.k)} {X' : Sys (Fun F.k)} {t : Finset (Sys Ω)} {a e h ε : ℝ} {N A : Ω.Sub Unit}

theorem Side.Common.exists_off {C : Y.Copy X T} {O : C.Side K.f t a e} {J} (c : O.Common P N A h ε J) (i : Y.Symmetric P) (r : R.Countable) (cT : T.Countable)
    (l : Y.sites ⊆ T \ R) (l' : R ⊆ T) (n : On (T \ R) N) (o : On (T \ R) A) : ∃ J, On Rᶜ J ∧ O.Common P N A h ε J := by
  obtain ⟨g, f, j⟩ := Retraction.exists_spectators_off r (((cT.mono (Set.sdiff_subset (t := R))).union C.countable).union O.countable) (by sites [C.off, O.off]) J
  have e₁ := On.fixed (X := Fun.const K.k (Y.source ⊓ C.G) ⊓ fn S K.f (O.N ⊓ N)) (by sites [Y.on_source, C.on_G, O.on_N] using [← avoids]) f
  have e₂ := On.fixed (X := C.𝒜 ⊔ fn S K.f (O.A ⊔ A)) (by sites [C.on_𝒜, O.on_A] using [← avoids]) f
  refine ⟨_, j, ?_, ?_, ?_, ?_⟩
  · rw [← e₁, SitedFieldEmbedding.map_perm]; exact (perm g).mono c.le
  · rw [← On.fixed (X := A ⊔ O.B) (by sites [O.on_B]) f]; exact i _ _ _ g c.right fun s m => f s (.inl (.inl (l m)))
  · rw [← e₂, SitedFieldEmbedding.map_perm, Emb.excess_hom_eq]; exact c.left
  · rw [← e₁, SitedFieldEmbedding.map_perm, Emb.excess_hom_eq]; exact c.corank

section
variable (C : Y.Copy X T) (sub : Y.sites ⊆ Y'.sites) (d : Disjoint Y'.sites R) (l : Y'.sites ∪ R ⊆ T) (w' : Y'.source = ⊤)
  (x : Maass.sys (s.onFun (Fun.const K.k C.G)) (s.onFun C.𝒜) = X')

include sub d l in
theorem off_spectator : On Rᶜ C.G ∧ On Rᶜ C.𝒜 := ⟨by sites [C.on_G, C.off], by sites [C.on_𝒜, C.off]⟩

@[simps] def retract : Y'.Copy X' Y'.sites where
  T := C.T ∪ R
  countable := C.countable.union s.countable
  off := by sites [C.off]
  G := s C.G
  on_G := s.on (C.off_spectator sub d l).1 C.on_G
  𝒜 := s.onFun C.𝒜
  on_𝒜 := On.mono (s.onFun.on (C.off_spectator sub d l).2 C.on_𝒜) (by sites)
  sys := by rw [w', top_inf_eq, ← s.onFun_const (C.off_spectator sub d l).1, x]

theorem exists_side (O : C.Side K.f t a (min e (1 / 2))) (w : Y.source = ⊤) (u : Y'.unit = Y.unit) (r : X'.rank = X.rank)
    (takes : ∀ J A δ, On Rᶜ J → On (Y'.sites ∪ R)ᶜ A → P J A δ → P' (s J) A δ) :
    ∃ O' : (C.retract σ s sub d l w' x).Side F.f t a e, O'.T = O.T ∧ ∀ N A h J, ∀ ε > 0, On (T \ (Y'.sites ∪ R)) N → On (T \ (Y'.sites ∪ R)) A → On Rᶜ J →
      O.Common (fun J A δ => ∀ δ' ≥ δ, P J A δ') N A h (ε / 3) J → O'.Common (fun J A δ => ∀ δ' ≥ δ, P' J A δ') N A h ε (s J) := by
  obtain ⟨oG, o𝒜⟩ := C.off_spectator sub d l
  have D : C.T ∪ O.T ⊆ Rᶜ := by sites [C.off, O.off]
  have L : Lowers K.f F.f (C.T ∪ O.T) (s ·) :=
    ⟨fun o => s.rk_eq (On.mono o D), fun a b => s.mono (On.mono a D) (On.mono b D),
      fun l o => On.mono (s.on (On.mono o (l.trans D)) o) (Set.union_subset_union_right _ (Set.subset_compl_comm.1 D)),
      fun o => by rw [← σ.comm]; exact s.fixes (F.f.on (On.mono o D))⟩
  have lo := O.firm _ _ L
  have ⟨oN, oA, oB⟩ := And.intro (On.mono (On.inr O.on_N) D) (And.intro (On.mono (On.inr O.on_A) D) (On.mono O.on_B D))
  have hi : exc (Fun.const F.k (s C.G) ⊓ fn S F.f O.N) (fn S F.f O.B) ≤ O.ρ := by
    rw [← O.rank, ← s.onFun_const oG, ← retract_fn σ s oB, ← (retract_indep σ s oN (by simpa) (by sites [C.on_G, O.on_N, O.off] using [← avoids])).1]
    exact s.onFun.exc_value_le₂ (Class.inf _ (by simpa) (by simpa)) (by simpa)
  have un := O.unit.2
  have ⟨e₁, e₂⟩ := And.intro (min_le_left e (1 / 2)) (min_le_right e (1 / 2))
  have pos : 0 ≤ Y.unit / (O.κ * exc O.N O.A * X.rank) := by have := Y.pos; have := O.pos; have := X.rank_nonneg; have := exc_nonneg O.N O.A; positivity
  generalize ρ : exc (Fun.const F.k (s C.G) ⊓ fn S F.f O.N) (fn S F.f O.B) = ρ' at lo hi
  rw [mul_div_right_comm] at lo un
  have three : O.ρ ≤ 3 * ρ' := not_lt.1 fun h => by rcases pos.eq_or_lt with p | p <;> nlinarith
  refine ⟨{ O with
    off := by rw [retract_T]; sites [O.off]
    box := O.box.imp fun _ h => ⟨h.1.mono e₁ e₁, h.2⟩
    tilt i Λ l := (O.tilt i Λ l).trans (by linarith)
    hull X m o Λ l := (O.hull X m o Λ l).trans (by gcongr)
    on_B := by rw [retract_T]; sites [O.on_B]
    ρ := ρ', rank := ρ
    unit := by rw [u, r, mul_div_right_comm]; constructor <;> nlinarith
    firm f y c := by
      have c : Lowers F.f f (C.T ∪ O.T ∪ R) y := Set.union_right_comm .. ▸ c
      have := O.firm f _ (c.comp L Set.subset_union_left fun o => s.on (On.mono o D) o)
      rw [u, r]; exact le_trans (by linarith) this },
    rfl, fun N A h J ε p n a j c => ?_⟩
  have le := c.le; have corank := c.corank
  rw [w, top_inf_eq] at le corank
  have o : On Rᶜ (Fun.const K.k C.G ⊓ fn S K.f (O.N ⊓ N)) := by sites using [← avoids]
  have j' := (Fun.const _).on j
  have q := (retract_indep σ s (A := O.N ⊓ N) (by sites) ((Fun.const _).on oG) (by sites [C.on_G, C.off, O.on_N, O.off] using [← avoids])).1
  rw [s.onFun_const oG] at q
  refine ⟨?_, fun δ d => takes _ _ _ j (by dsimp; sites [O.on_B, O.off, C.off]) (c.right δ (le_trans ?_ d)), ?_, ?_⟩ <;> dsimp only [retract]
  · rw [w', top_inf_eq, ← q, ← s.onFun_const j]; exact s.onFun.mono j' o le
  · exact mul_le_mul_of_nonneg_right (by nlinarith) (exc_nonneg ..)
  · rw [r, ← s.onFun_const j, ← (retract_indep σ s (by sites) o𝒜 (by sites [C.on_𝒜, C.off, O.on_A, O.off] using [← avoids])).2]
    have := X.rank_nonneg
    exact (s.onFun.exc_value_le₂ j' (by sites using [← avoids])).trans
      (c.left.trans (by gcongr ?_ * _ * _ * _; exacts [exc_nonneg .., exc_nonneg .., div_le_self p.le (by norm_num)]))
  · rw [r, w', top_inf_eq, ← q, ← s.onFun_const j]; exact (s.onFun.exc_value_le₂ o j').trans corank

end
end Copy

variable (sub : Y.sites ⊆ Y'.sites) (d : Disjoint Y'.sites R) (w : Y.source = ⊤) (w' : Y'.source = ⊤) (u : Y'.unit = Y.unit) (i : Y.Symmetric P) (i' : Y'.Symmetric P')
  (takes : ∀ J A δ, On Rᶜ J → On (Y'.sites ∪ R)ᶜ A → P J A δ → P' (s J) A δ)
include sub d w w' u i i' takes

theorem Copy.exists_retract {X} (C₀ : Y.Copy X Y.sites) (le : X.kernel ≤ X.source) :
    ∃ (N A : _) (C' : Y'.Copy (Maass.sys (s.onFun N) (s.onFun A)) Y'.sites), On Rᶜ N ∧ On Rᶜ A ∧ A ≤ N ∧ X = Maass.sys N A ∧ ∀ a e 𝒱 𝒲,
      (∀ p ∈ 𝒱, 0 < p.2.2 ∧ (p.1, p.2.1, p.2.2 / 3) ∈ 𝒲) → C₀.Shares K.f P a (min e (1 / 2)) 𝒲 → C'.Shares F.f P' a e 𝒱 := by
  have cR := Y'.countable.union s.countable
  obtain ⟨C₁, conj⟩ := C₀.exists_rebase cR (sub.trans Set.subset_union_left)
  obtain ⟨oG, o𝒜⟩ := C₁.off_spectator sub d le_rfl
  have le := C₁.kernel_le le; have eq := C₁.sys; have oN := (Fun.const _).on oG
  rw [w, top_inf_eq] at le eq
  refine ⟨_, _, C₁.retract σ s sub d le_rfl w' rfl, oN, o𝒜, le, eq.symm, fun a e 𝒱 𝒲 v h T₀ c₀ l₀ => ?_⟩
  have (V : Sys Ω) : ∃ (N A : _) (U : Set Site), U.Countable ∧ Disjoint (Y'.sites ∪ R) U ∧ On U N ∧ On U A ∧ Maass.sys N A = V := by
    obtain ⟨N, A, rfl⟩ := V.exists_rep
    obtain ⟨U, c, n, a⟩ := Site.exists_large ((eventually_on N).and (eventually_on A))
    obtain ⟨g, d⟩ := Site.exists_disjoint c cR
    exact ⟨_, _, _, c.image g, d, On.image n g, On.image a g, sys_perm ..⟩
  choose N A U cU dU n oA rep using this
  obtain ⟨T, cT, l, lU⟩ : ∃ T : Set Site, T.Countable ∧ Y'.sites ∪ R ⊆ T ∧ ∀ p ∈ 𝒱, U p.1 ⊆ T \ (Y'.sites ∪ R) :=
    ⟨_, cR.union (𝒱.countable_toSet.biUnion fun p _ => cU p.1), Set.subset_union_left,
      fun p m s k => ⟨.inr (Set.mem_biUnion m k), (dU _).notMem_of_mem_right k⟩⟩
  obtain ⟨C, g, h⟩ := h T cT fun _ m => l (.inl (sub m))
  obtain ⟨g, fix, p, q⟩ := conj T l C g
  replace p : perm g (s C₁.G) = s C.G := by rw [← p, s.map_perm oG fun _ m => fix _ (.inr m)]
  replace q : perm g (s.onFun C₁.𝒜) = s.onFun C.𝒜 := by rw [← q, s.onFun.map_perm o𝒜 fun _ m => fix _ (.inr m)]
  have x : Maass.sys (s.onFun (Fun.const _ C₁.G)) (s.onFun C₁.𝒜) = Maass.sys (s.onFun (Fun.const _ C.G)) (s.onFun C.𝒜) :=
    sys_eq_iff.2 ⟨g, by rw [s.onFun_const oG, s.onFun_const (C.off_spectator sub d l).1, ← p, SitedFieldEmbedding.map_perm], q⟩
  refine ((C.retract σ s sub d l w' x.symm).exists_shares (fun _ _ _ _ h x δ l => i' _ _ _ _ (h δ l) x) (fun t => ?_) c₀ l₀).imp fun C' =>
    .imp_left fun ⟨k, f, a, b⟩ => ⟨k * g, fun s m => by simp [fix s (.inl m), f s m], by simpa [perm_mul, p] using a, by simpa [perm_mul, q] using b⟩
  obtain ⟨O, h⟩ := h t
  obtain ⟨O', eT, new⟩ := C.exists_side σ s sub d l w' x.symm O w u (by rw [s.onFun.rank_sys oN o𝒜 le, eq]) takes
  refine ⟨O', fun p m => ?_⟩
  have n := On.mono (n _) (lU p m); have a := On.mono (oA _) (lU p m)
  have l₁ : T \ (Y'.sites ∪ R) ⊆ T \ Y.sites := by sites
  have l₂ : T \ (Y'.sites ∪ R) ⊆ T \ R := by sites
  have l₃ : T \ (Y'.sites ∪ R) ⊆ (Y'.sites ∪ (C.T ∪ R) ∪ O'.T)ᶜ := by rw [eT]; sites [C.off, O.off]
  obtain ⟨J, c⟩ := h _ (v p m).2 _ _ (On.mono n l₁) (On.mono a l₁) (rep _)
  obtain ⟨J, j, c⟩ := c.exists_off (fun _ _ _ _ h x δ l => i _ _ _ _ (h δ l) x) s.countable cT (by sites) (by sites) (On.mono n l₂) (On.mono a l₂)
  exact ⟨_, _, _, On.mono n l₃, On.mono a l₃, rep _, new _ _ _ _ _ (v p m).1 n a j c⟩

theorem IsModel.retract [RetractionsFall] {r X α b} (h : Y.IsModel K.f P r X) (op : Nef ((b, 0) - α)) (l : K.surf.proj (K.surf.V.family.cls X) ≼ σ.cl α) :
    ∃ X', Y'.IsModel F.f P' r X' ∧ F.surf.proj (F.surf.V.family.cls X') ≼ α := by
  classical
  obtain ⟨C, η, pos, shares⟩ := h.copies
  choose N A C' n o le eq new using fun n => (C n).exists_retract σ s sub d w w' u i i' takes (h.le n)
  obtain rfl := funext eq
  obtain ⟨rat, deg, cls⟩ := s.sequence_falls σ n o le h.rational
  refine ⟨_, ⟨rat, (Finset.sum_le_sum fun i _ => deg i).trans h.deg, fun i => kernel_le_iff.2 (s.onFun.mono (o i) (n i) (le i)), C', (η <| · / 3),
    fun _ _ => pos _ (by positivity), fun a a0 a1 e e0 𝒱 v => ?_⟩, cls _ _ op l⟩
  refine (shares a a0 a1 _ (lt_min e0 one_half_pos) (𝒱.image fun p => (p.1, p.2.1, p.2.2 / 3)) (Finset.forall_mem_image.2 fun p m => ?_)).mono
    fun n => new n _ _ _ _ fun p m => ⟨(v p m).1, Finset.mem_image_of_mem _ m⟩
  obtain ⟨p0, z, z1, l, b⟩ := v p m
  exact ⟨by positivity, z, z1, by nlinarith [sq_nonneg z], b⟩

end Presented
end RankTwoForms.Descent
