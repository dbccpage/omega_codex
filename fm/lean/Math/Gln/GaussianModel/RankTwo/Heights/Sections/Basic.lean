import Gln.GaussianModel.RankTwo.Heights.Basic
import Gln.GaussianModel.RankTwo.Heights.MarkovInequality
import Gln.GaussianModel.RankTwo.Heights.Sections.Defs
import Gln.GaussianModel.RankTwo.Heights.Sections.LatticePreservingMaps

namespace RankTwoForms.Heights
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField Sections

variable {Ω E : Lin} [Tensor Ω] [Complete Ω] [Tensor E] [Complete E] [IsRich E] {S : GenericSurface Ω} {j : SitedFieldEmbedding S.const.lin E}
  {𝒮 : Sizes S j} {𝓛 : Legs S j} {ι κ : Type} [Finite ι] [Finite κ] {T T' : Set Site} {Z Z' : E.Sub Unit} {Γ A X Y : E.Sub ι}
  {R : E.Sub (ι ⊕ κ)} {f g : MainLog → ℝ} {H H' M M' c c' δ η η' ε ε' θ τ t : ℝ}

theorem bdd_len {K : Lin} [Tensor K] [ValuedField K] {P : Type} {Y Z : P → K.Mod ι} {s t} (y : ∀ u, Y u ≤ ball s) (z : ∀ u, ball t ≤ Z u) :
    Bdd fun u => len (Y u) (Z u) := .of_mem fun u => ⟨len_nonneg .., len_mono (y u) (z u)⟩

@[fun_prop] theorem bdd_len_lat {K : Lin} [Tensor K] [ValuedField K] {P : Type} (X : P → K.Sub ι) (Z : P → K.Mod ι) (θ) :
    Bdd fun u => len (lat (X u)) (Z u ⊔ ball θ) := bdd_len (fun _ => lat_le_ball _) fun _ => le_sup_right

namespace Legs.MeanLe

theorem mono (h : 𝓛.MeanLe g c) (l : ∀ u, f u ≤ g u) (b : Bdd f := by fun_prop) (b' : Bdd g := by fun_prop) : 𝓛.MeanLe f c :=
  fun m u => (m.mono l).trans (h m u)

theorem of_le (h : 𝓛.MeanLe f c) (l : c ≤ c') : 𝓛.MeanLe f c' := fun m u => (h m u).trans l

protected theorem add (h : 𝓛.MeanLe f c) (k : 𝓛.MeanLe g c') : 𝓛.MeanLe (fun u => f u + g u) (c + c') :=
  fun m u => by simpa using add_le_add (h m u) (k m u)

theorem const_mul (h : 𝓛.MeanLe f c) (p : 0 ≤ t) : 𝓛.MeanLe (fun u => t * f u) (t * c) :=
  fun m u => by simpa using mul_le_mul_of_nonneg_left (h m u) p

protected theorem const (c) : 𝓛.MeanLe (fun _ => c) c := fun m u => by have := u.isMean; simp

theorem likely (h : 𝓛.MeanLe f c) (n : ∀ u, 0 ≤ f u) (p : 0 < t) (l : c ≤ η * t) (b : Bdd f := by fun_prop) : 𝓛.Likely η fun u => f u ≤ t :=
  .of_mean n p (h.of_le l)

end Legs.MeanLe

namespace Sizes.Scalar
variable (h : 𝒮.Scalar T H Z)

protected theorem bot (p : 0 ≤ H) : 𝒮.Scalar ∅ H ⊥ := ⟨by simp, by simp, by simp, (BothSizesLeCost.neutral (Class.bot _)).mono (by simpa)⟩

include h

theorem pos : 0 < 1 - rk Z := sub_pos.2 h.rk_lt
protected theorem nonneg : 0 ≤ H := nonneg_of_mul_nonneg_right h.costs.nonneg h.pos

protected theorem mono (l : H ≤ H') : 𝒮.Scalar T H' Z := { h with costs := h.costs.mono (mul_le_mul_of_nonneg_left l h.pos.le) }

theorem of_subset (l : T ⊆ T') (c : T'.Countable) : 𝒮.Scalar T' H Z := ⟨c, On.mono h.on_sites l, h.rk_lt, h.costs⟩

protected theorem perm (g : Equiv.Perm Site) : 𝒮.Scalar (g '' T) H (GaussianFoundations.perm g Z) :=
  ⟨h.countable.image g, On.image h.on_sites g, by simpa using h.rk_lt, by simpa using h.costs.perm g⟩

theorem rk_sup (k : 𝒮.Scalar T' H' Z') (d : Disjoint T T') : 1 - rk (Z ⊔ Z') = (1 - rk Z) * (1 - rk Z') := by
  rw [(On.indep h.on_sites k.on_sites d).rk_sup, sub_sub_cancel]

protected theorem sup (k : 𝒮.Scalar T' H' Z') (d : Disjoint T T') : 𝒮.Scalar (T ∪ T') (H + H') (Z ⊔ Z') := by
  refine ⟨h.countable.union k.countable, by sites [h.on_sites, k.on_sites], sub_pos.1 (h.rk_sup k d ▸ mul_pos h.pos k.pos), ?_⟩
  convert h.costs.sup_pow k.costs h.on_sites (On.compl k.on_sites d) using 1
  · simp [h.rk_sup k d]; ring
  · simp

theorem hasSize (i) : 𝒮.HasSize i H (sys ⊤ (Fun.const E Z)) := .of_sized (by simpa using h.costs i) (by simpa using h.rk_lt)

theorem isScalar : IsScalar (sys ⊤ (Fun.const E Z)) := ⟨⊤, Z, by simpa [exc] using h.rk_lt, by simp⟩

end Sizes.Scalar

namespace Sizes.Obeys
variable (h : 𝒮.Obeys T Z M ε Γ A)
include h

protected theorem mono (p : 0 < M') (l : M' ≤ M) (e : ε ≤ ε') : 𝒮.Obeys T Z M' ε' Γ A :=
  fun _ _ o s => (h o s).trans (by have := s.nonneg; have := sub_nonneg.2 (rk_le_one Z); gcongr)

theorem of_subset (l : T ⊆ T') : 𝒮.Obeys T' Z M ε Γ A := fun _ _ o => h (by sites)

protected theorem perm (g : Equiv.Perm Site) : 𝒮.Obeys (g '' T) (GaussianFoundations.perm g Z) M ε (GaussianFoundations.perm g Γ) (GaussianFoundations.perm g A) := fun B b o s => by
  obtain ⟨B, rfl⟩ : ∃ C, GaussianFoundations.perm g C = B := ⟨GaussianFoundations.perm g⁻¹ B, by simp⟩
  have := h (B := B) (by simpa using on_perm.1 o) (Sized.perm_iff.1 s)
  simpa using ((GaussianFoundations.perm g).excess_hom_eq ..).trans_le this

theorem excess_le_of_bothSizesLe (o : On Tᶜ X) (s : 𝒮.BothSizesLeCost c X) : exc Γ (X ⊔ Z.pow ι) ≤ (1 - rk Z) * (2 * exc A X + c / M + ε) := by
  rw [← (Fun.const E).excess_hom_eq Γ]
  simpa using h (by simpa using o) (s 1)

end Sizes.Obeys

namespace Legs
variable (𝓛)

theorem lat_sup_neutral (x : 𝓛.neutral X) (y : 𝓛.neutral Y) (u) : lat (𝓛.emb u X ⊔ 𝓛.emb u Y) = lat (𝓛.emb u X) ⊔ lat (𝓛.emb u Y) :=
  lat_sup (by rw [𝓛.emb_neutral u x, 𝓛.emb_neutral u y]; simpa using 𝓛.red_sup x y)

theorem lat_map_neutral (x : 𝓛.neutral X) (f : Mat ι κ) (u) : lat ((𝓛.emb u X).map f) = (lat (𝓛.emb u X)).map f := by
  refine le_antisymm (fun y m => ?_) (lat_map_le ..)
  have e := 𝓛.lat_sup_neutral (X := X.prod (⊥ : E.Sub κ)) (Y := relOfMat f) (by in_class) (by unfold relOfMat; in_class) u
  simp only [lat, Hom.map_map, mem_inf, mem_map] at m
  obtain ⟨⟨x, a, rfl⟩, b⟩ := m
  have : Sum.elim (fun _ : ι => 0) (f.app x) ∈ lat (𝓛.emb u (X.prod (⊥ : E.Sub κ)) ⊔ 𝓛.emb u (relOfMat f)) := by
    refine mem_inf.2 ⟨?_, by rw [← ball_prod]; exact rel_prod.2 ⟨zero_mem _, b⟩⟩
    rw [Hom.map_sup]
    exact mem_sup.2 ⟨-Sum.elim x 0, neg_mem (by simpa), Sum.elim x (f.app x), by simp [relOfMat], by ext (i | i) <;> simp⟩
  obtain ⟨v, p, w, q, s⟩ := mem_sup.1 (e ▸ this)
  obtain rfl := eq_sub_of_add_eq' s
  rw [Lax.map_prod, lat_prod, mem_iff_rel, rel_prod] at p
  replace q := lat_le_sub _ q
  simp only [Hom.map_relOfMat, mem_iff_rel, rel_relOfMat] at q
  refine mem_map.2 ⟨_, neg_mem p.1, ?_⟩
  have z k : v (.inr k) = 0 := congrFun (by simpa using p.2 : (fun k => v (.inr k)) = 0) k
  simpa [z, Pi.neg_def] using q

theorem embeddedLattice_sup (x : 𝓛.neutral X) (y : 𝓛.neutral Y) (u) : 𝓛.embeddedLattice Z (X ⊔ Y) u = 𝓛.embeddedLattice Z X u ⊔ 𝓛.embeddedLattice Z Y u := by
  simp only [embeddedLattice, Hom.map_sup, 𝓛.lat_sup_neutral x y, ← sup_sup_distrib_right]

@[gcongr] theorem auxiliary_mono (z : Z ≤ Z') (l : X ≤ Y) (u) : 𝓛.embeddedLattice Z X u ≤ 𝓛.embeddedLattice Z' Y u := by unfold embeddedLattice; gcongr

theorem relImage_relationLattice_le (n : 𝓛.neutral R) (t : R.map .fst = ⊤) (f : R.comap .inr = ⊥) (i : Indep R Z) (u θ) :
    (sub (𝓛.emb u R)).relImage (𝓛.embeddedLattice Z Γ u ⊔ ball θ) ≤ 𝓛.embeddedLattice Z (R.relImage Γ) u ⊔ ball θ := by
  have t' : (sub (𝓛.emb u R)).map .fst = ⊤ := by simp only [← Hom.map_map, t, Lax.map_top]
  have f' : (𝓛.emb u R).comap .inr = ⊥ := by rw [← Hom.map_comap, f]; simp
  refine (relImage_sup_of_total t' ..).trans (sup_le_sup ((relImage_sup_of_total t' ..).trans (sup_le_sup ?_ ?_))
    (relImage_ball_le f' (𝓛.lat_map_neutral n ..) θ))
  · simpa using relImage_lat_le f' (𝓛.lat_map_neutral n ..) _
  · simpa using sub.mono ((𝓛.emb u).mono (relImage_pow_le f i))

theorem map_relationLattice_le (f : Mat ι κ) (u θ) : (𝓛.embeddedLattice Z Γ u ⊔ ball θ).map f ≤ 𝓛.embeddedLattice Z (Γ.map f) u ⊔ ball θ := by
  simp only [embeddedLattice, Lin.Sub.map_sup, Hom.map_map, Lax.map_pow]
  exact sup_le_sup (sup_le_sup (lat_map_le ..) (map_pow_le ..)) (map_ball_le ..)

variable {𝓛}

theorem relationLattice_perm_eq_move (g u) : 𝓛.embeddedLattice (perm g Z) (perm g Γ) u = move g (𝓛.embeddedLattice Z Γ u) := by simp [embeddedLattice, move_sub]

protected theorem Fills.perm (h : 𝓛.Fills Z δ η Γ A) (g) : 𝓛.Fills (perm g Z) δ η (perm g Γ) (perm g A) where
  generic := by simpa using ((perm g).excess_hom_eq ..).trans_le h.generic
  mean l := by
    convert h.mean l using 2
    · rw [← len_move g (lat (𝓛.emb _ A))]; simp [relationLattice_perm_eq_move]
    · simp

protected theorem IsPower.perm {Γ} (h : 𝓛.IsPower Z τ ε Γ) (g) : 𝓛.IsPower (perm g Z) τ ε (perm g Γ) where
  le := by
    convert h.le using 2
    · rw [← len_move g (lat (𝓛.emb _ Γ))]; simp [move_sub]
    · simp
  ge l := by
    convert h.ge l using 2
    · rw [← len_move g _ (𝓛.embeddedLattice Z Γ _ ⊔ _)]; simp [relationLattice_perm_eq_move]
    · simp

end Legs
end RankTwoForms.Heights
