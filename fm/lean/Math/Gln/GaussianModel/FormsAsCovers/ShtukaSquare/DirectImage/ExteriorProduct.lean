import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.DirectImage.Cokernel
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Smooth.Kleiman

noncomputable section
namespace FormsAsCovers.Blur.Image
open GaussianFoundations.Laurent QuaternionForms Function Set
open Grand.Variety (ev od map_ev map_oddEmbedding exists_move_on)
open Gens (all)
open scoped ENNReal

variable {R R₂ ι J 𝔾 : Type} [Sections R] [OpField R₂] {s A : R} {t T c a : ℝ} {b : ι → ℝ} {P : ι → R}

theorem copy_mem (g : 𝔖) (m : s ∈ sec R a) : g • s ∈ sec R a := by
  obtain ⟨θ, k, u, -, e⟩ := CField.swaps_const g ∅ (fun _ => s) countable_empty (by simp)
  obtain ⟨θ', inv⟩ := (Const.isUnit_coe (c := .mk θ k) |>.1 u).exists_right_inv
  simpa only [e 0, mul_assoc, show θ * θ' = 1 from congrArg Const.val inv, mul_one] using mul_const_mem (const_mul_mem k m) θ'.mem

theorem move_mem (J) (m : s ∈ sec R a) : move J s ∈ sec R a := let ⟨g, e⟩ := exists_move_eq J s; e ▸ copy_mem g m

section
variable (Y : Space R) {X : ℝ → Submodule Y.Λ Y.Amb} {𝔯 : Set (ℝ × R)}

theorem relations_le (mem : ∀ l, P l ∈ sec R (b l)) (T) : relations Y.Γ b P T ≤ Y.Γ T := iSup_le fun l => (Y.im_le (move_mem _ (mem l)) _).trans (by simp)

theorem len_move [Countable ι] (J) (s : ι → R) (t : ι → ℝ) : Y.G (⨆ k, Y.im (move J (s k)) (t k)) ⊥ = Y.G (⨆ k, Y.im (s k) (t k)) ⊥ := by
  obtain ⟨g, e⟩ := exists_move_on J (countable_range s)
  simpa only [forall_mem_range.1 e] using len_copy Y g s t

def cokernel (mem : ∀ l, P l ∈ sec R (b l)) : Y.Quotient :=
  let Z : ℝ → Submodule Y.Λ Y.Amb := relations Y.Γ b P
  have stable {a t s} {ξ : Y.Amb} (m : s ∈ sec R a) : ξ ∈ Z t → ev s • ξ ∈ Z (a + t) := relations_smul (Y.smul_mem (move_mem _ m))
  { toSpace := { Y with
      left := .compHom _ ev
      comm := letI := Y.left; @SMulCommClass.mk R Y.Λ Y.Amb ⟨fun s ξ => ev s • ξ⟩ _ fun s => Y.comm.smul_comm (ev s)
      smul_mem := fun m => Y.smul_mem (move_mem _ m) }
    mult := 1
    len_eq _ _ := (congrArg ENNReal.toReal (len_move Y ..)).trans (one_mul _).symm
    Z, le := relations_le Y mem, stable }

def ideal₁ (X : ℝ → Submodule Y.Λ Y.Amb) (𝔯 : Set (ℝ × R)) (T : ℝ) : Submodule Y.Λ Y.Amb := ⨆ p ∈ 𝔯, Y.times p.2 (X (T - p.1))

def singles₁ [DecidableEq J] (𝔯 : J → Set (ℝ × R)) : Set (ℝ × (J → R)) := ⋃ j, Prod.map id (Pi.single j) '' 𝔯 j

theorem spanOf_singles₁ [Finite J] [DecidableEq J] (X) (𝔯 : J → Set (ℝ × R)) (T) : spanOf X (singles₁ 𝔯) T = .pi univ fun j => ideal₁ Y X (𝔯 j) T := by
  rw [← Submodule.iSup_map_single, spanOf, singles₁, iSup_iUnion]
  simp only [iSup_image, ideal₁, Space.times, Submodule.map_iSup, ← Submodule.map_comp]
  exact iSup_congr fun j => biSup_congr fun p _ => congrArg (Submodule.map · _) (by ext ξ i; by_cases e : i = j <;> simp [e])

theorem singles₁_mem [DecidableEq J] {𝔯 : J → Set (ℝ × R)} {Q : ℝ → Prop} (h : ∀ j, ∀ p ∈ 𝔯 j, Q p.1 ∧ p.2 ∈ sec R p.1) : ∀ p ∈ singles₁ 𝔯, Q p.1 ∧ ∀ i, p.2 i ∈ sec R p.1 := by
  rintro _ ⟨_, ⟨j, rfl⟩, p, m, rfl⟩; exact ⟨(h j p m).1, fun i => by by_cases e : i = j <;> simp [e, h j p m]⟩

theorem len_corner {W Z : Submodule Y.Λ Y.Amb} (c : A ∈ consts R) (i : A * A = A) (w : W ≤ Y.im A T) (z : Z ≤ Y.Γ T) :
    Y.G (Y.Γ T) (Y.im (1 - A) T ⊔ W ⊔ Z) = Y.G (Y.im A T) (W ⊔ Y.times A Z) := by
  have fix : Y.times A W ≤ W := Y.times_le.2 fun ξ m => by obtain ⟨η, -, rfl⟩ := w m; simpa [← mul_smul, i] using m
  refine le_antisymm ?_ ((Y.G.anti_right ?_).trans (Y.G.map_le (Y.act A) ..))
  · have one {ξ} (m : ξ ∈ Y.Γ T) : ξ - A • ξ ∈ Y.im (1 - A) T := ⟨ξ, m, by simp [sub_smul]⟩
    refine (Y.G.mono_left (X' := Y.im (1 - A) T ⊔ Y.im A T) fun ξ m => sub_add_cancel ξ _ ▸ Submodule.add_mem_sup (one m) ⟨ξ, m, rfl⟩).trans ((Y.G.sup_le_add ..).trans ?_)
    rw [Y.G.eq_zero (le_sup_of_le_left le_sup_left), zero_add]
    exact Y.G.anti_right (sup_le (le_sup_of_le_left le_sup_right) (Y.times_le.2 fun ξ m =>
      sub_sub_cancel ξ (A • ξ) ▸ sub_mem (Submodule.mem_sup_right m) (Submodule.mem_sup_left (Submodule.mem_sup_left (one (z m))))))
  · change Y.times A _ ≤ _
    rw [Y.times_sup, Y.times_sup, ← Y.times_mul]; exact sup_le_sup_right (by simpa [mul_sub, i]) _

end

variable [Group 𝔾] [MulSemiringAction 𝔾 R] {𝒮 : ℝ × ℝ → AddSubgroup R₂} {B : Space₂ 𝒮} {Y : Space R} {x : R →ₒ R₂} {𝓓 : Set ℝ} {𝓢 𝔞 𝔟 𝔠 : Gens R₂}
  {Φ : ℝ × ℝ → R₂ → R} {γ : 𝔾 → R₂ ≃+* R₂}

theorem map_singles₁ [DecidableEq J] (g : 𝔾) (𝔯 : J → Set (ℝ × R)) : mapColumns (g • ·) (singles₁ 𝔯) = singles₁ fun j => Prod.map id (g • ·) '' 𝔯 j := by
  simp only [mapColumns, singles₁, image_iUnion, image_image]
  exact iUnion_congr fun j => image_congr fun p _ => Prod.ext rfl (funext fun i => by by_cases e : i = j <;> simp [e])

variable (B Y x γ) in
structure Translates : Prop where
  sym : Y.Symmetric 𝔾
  strong : Y.Strong 𝔾
  respects (g : 𝔾) : B.Respects ⊥ (γ g)
  copy (g : 𝔾) (h : 𝔖) (f : R₂) : γ g (h • f) = h • γ g f
  snd (g : 𝔾) (s : R) : γ g (x s) = x (g • s)

theorem Translates.move (k : Translates B Y x γ) (g : 𝔾) (J) (s : R) : g • moveHom J s = moveHom J (g • s) := x.injective <| by
  simp only [← k.snd, moveHom_apply, map_move J x (by simp), map_move J (γ g) (k.copy g)]

def push (Φ : ℝ × ℝ → R₂ → R) (𝔞 : Gens R₂) : Set (ℝ × R) := (fun p => (p.1.2, Φ p.1 p.2)) '' 𝔞

namespace IsImage
variable (i : IsImage B Y x t c 𝓓 𝓢 Φ) (mT : T ∈ 𝓓) [Finite ι] (mb : ∀ l, b l ∈ 𝓓) (mem : ∀ l, P l ∈ sec R (b l))
include i mT mb mem

theorem single {D : ι → ℝ × ℝ} {f : ι → R₂} (m : ∀ k, (D k, f k) ∈ 𝓢) :
    B.G (⨆ k, (B.Γ ((t, T) - (D k + (0, b k)))).map (DistribSMul.toLinearMap B.Λ B.Amb (ev (f k) * od (x (P k))))) ⊥ =
      .ofReal c * Y.G (⨆ k, Y.im (ev (Φ (D k) (f k)) * od (P k)) (T - ((D k).2 + b k))) ⊥ := by
  have := i.len (Ω := Unit) (f := fun k _ => f k) mT mb (fun k _ => m k) mem
  rw [← B.G.map_eq (f := .proj ()) (Equiv.funUnique ..).injective, ← Y.G.map_eq (f := .proj ()) (Equiv.funUnique ..).injective] at this
  simp only [Submodule.map_bot, Submodule.map_iSup, ← Submodule.map_comp, sub_sub] at this
  simp only [Prod.sub_def, Prod.fst_add, Prod.snd_add, add_zero]; exact this

variable (h : HasImage B Y x)
include h

theorem snd (one : (0, 1) ∈ 𝓢) : B.G (⨆ k, (B.Γ ((t, T) - (0, b k))).map (DistribSMul.toLinearMap B.Λ B.Amb (x (P k)))) ⊥ =
    .ofReal (c * ‖Φ 0 1‖) * Y.G (⨆ k, Y.im (P k) (T - b k)) ⊥ := by
  have := i.single mT mb mem fun _ => one
  simp only [map_one, _root_.one_mul, zero_add, Prod.snd_zero, Space.im, Y.times_mul, ← Y.times_iSup] at this
  rw [← (B.keeps_move h.algebra GaussianFoundations.TestsBoundedBy.odd).iSup _ fun k => h.snd_mem (mem k), ENNReal.ofReal_mul' (norm_nonneg _), mul_assoc, ← len_move Y GaussianFoundations.TestsBoundedBy.odd]
  let M := cokernel Y mem
  let Z : Space R := { M.toSpace with Γ := M.Z, smul_mem := M.stable, finite := fun t => M.ne_top (M.le t) }
  refine this.trans (congrArg _ ((ENNReal.ofReal_toReal (Z.ne_top (Z.im_le (const_mem i.const) T))).symm.trans ?_))
  change ENNReal.ofReal (Z.len (Z.im _ T)) = _
  rw [Z.len_const i.const, ENNReal.ofReal_mul (norm_nonneg _), Space.len, ENNReal.ofReal_toReal (Z.finite T)]; rfl

omit [Finite ι] mb mem in
theorem excess_eq (zero : 0 ∈ 𝓓) (sub : 𝓢 ⊆ all 𝒮) (fa : 𝔞.Finite) (fb : 𝔟.Finite) (la : 𝔞 ⊆ 𝓢) (lb : 𝔟 ⊆ 𝓢) :
    B.excess 𝔞 𝔟 (t, T) = .ofReal c * Y.G (ideal₁ Y Y.Γ (push Φ 𝔞) T) (ideal₁ Y Y.Γ (push Φ 𝔟) T) := by
  have this {𝔞 : Gens R₂} (f : 𝔞.Finite) (l : 𝔞 ⊆ 𝓢) : B.G (B.ideal B.Γ 𝔞 (t, T)) ⊥ = .ofReal c * Y.G (ideal₁ Y Y.Γ (push Φ 𝔞) T) ⊥ := by
    have := f.to_subtype
    rw [Space₂.ideal, ideal₁, push, iSup_image, iSup_subtype', iSup_subtype', ← (B.keeps_move h.algebra GaussianFoundations.TestsBoundedBy.even).iSup _ fun p : 𝔞 => sub (l p.2),
      ← len_move Y GaussianFoundations.TestsBoundedBy.even]
    simpa only [map_one, mul_one, Prod.mk_zero_zero, add_zero] using!
      i.single (b := fun _ => 0) (D := (·.1.1)) (f := (·.1.2)) mT (fun _ => zero) (fun _ => const_mem (one_mem _)) fun p : 𝔞 => l p.2
  have e := this (fb.union fa) (union_subset lb la)
  rw [B.ideal_union, push, image_union, ideal₁, iSup_union, Gauge.sup_left, Gauge.sup_left, sup_bot_eq, sup_bot_eq, mul_add] at e
  exact (ENNReal.add_right_inj (B.len_ne_top (B.isSub_Γ.ideal_le (lb.trans sub)))).1 (e.trans (congrArg (· + _) (this fb lb).symm))

variable (k : Translates B Y x γ) (zero : 0 ∈ 𝓓) (sub : 𝓢 ⊆ all 𝒮)
include k zero sub

theorem len_sup (g : 𝔾) (fa : 𝔞.Finite) (fc : 𝔠.Finite) (la : 𝔞 ⊆ 𝓢) (lc : 𝔠 ⊆ 𝓢) :
    let N := B.even h.algebra; let M := cokernel Y mem
    N.G (N.ideal N.Γ (𝔞.map (γ g)) (t, T) ⊔ N.ideal (B.odd (0, b ·) (x <| P ·)) (𝔠.map (γ g)) (t, T)) ⊥ =
      .ofReal c * M.G (ideal₁ M.toSpace M.Γ (Prod.map id (g • ·) '' push Φ 𝔞) T ⊔ ideal₁ M.toSpace M.Z (Prod.map id (g • ·) '' push Φ 𝔠) T) ⊥ := by
  have := fa.fintype; have := fc.fintype; have := Fintype.ofFinite ι
  let p : 𝔞 ⊕ 𝔠 × ι → (ℝ × ℝ) × R₂ := Sum.elim (·.1) (·.1.1)
  let e : 𝔞 ⊕ 𝔠 × ι → ℝ := Sum.elim (fun _ => 0) (b ·.2)
  let Q : 𝔞 ⊕ 𝔠 × ι → R := Sum.elim (fun _ => 1) (P ·.2)
  have mp : ∀ q, p q ∈ 𝓢 := Sum.rec (la ·.2) (lc ·.1.2)
  have mQ (q) : g⁻¹ • Q q ∈ sec R (e q) := k.sym.sec _ (q.rec (fun _ => const_mem (one_mem _)) (mem ·.2))
  have eq := i.single (b := e) (D := (p · |>.1)) (f := (p · |>.2)) mT (Sum.rec (fun _ => zero) (mb ·.2)) mQ mp
  rw [← (k.respects g).keeps.iSup _ fun q => h.mul_mem (f := ev _) (f' := od _) (h.algebra.move_mem _ (sub (mp q))) (h.algebra.move_mem _ (h.snd_mem (mQ q)))] at eq
  have m (q) : ev (Φ (p q).1 (p q).2) * od (g⁻¹ • Q q) ∈ sec R ((p q).1.2 + e q) := mul_mem_sec (move_mem _ (i.mem (mp q))) (move_mem _ (mQ q))
  rw [← (ENNReal.toReal_eq_toReal_iff' (Y.ne_top ((Y.sources_Γ _ T).iSup_le fun q => k.sym.sec g (m q))) (Y.ne_top ((Y.sources_Γ _ T).iSup_le m))).1 (k.strong.len g T m)] at eq
  have this (J f) : γ g (moveHom J f) = moveHom J (γ g f) := map_move J (γ g) (k.copy g) f
  simp only [RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, map_mul, smul_mul', ev, od, this, k.move, k.snd, smul_inv_smul, iSup_sum, iSup_prod, p, e, Q, Sum.elim_inl,
    Sum.elim_inr, map_one, mul_one, Prod.mk_zero_zero, add_zero] at eq
  simp only [Space₂.ideal, ideal₁, Gens.map, push, iSup_image]
  simp only [iSup_subtype']
  have a (D : ℝ × ℝ) (f) : (B.odd (0, b ·) (x <| P ·) ((t, T) - D)).map (DistribSMul.toLinearMap B.Λ B.Amb (ev f)) =
      ⨆ l, (B.Γ ((t, T) - (D + (0, b l)))).map (DistribSMul.toLinearMap B.Λ B.Amb (ev f * od (x (P l)))) := by
    simp only [Space₂.odd, relations, Submodule.map_iSup, ← Submodule.map_comp, sub_sub]
    exact iSup_congr fun _ => congrArg (Submodule.map · _) (LinearMap.ext fun _ => (mul_smul ..).symm)
  have a' (D f) : Y.times (ev f) (relations Y.Γ b P (T - D)) = ⨆ l, Y.im (ev f * od (P l)) (T - (D + b l)) := by
    simp only [relations, Y.times_iSup, Space.im, Y.times_mul, sub_sub]; rfl
  simp only [ev, od] at a a'
  simp only [← a, ← a'] at eq
  exact eq

theorem image_eq (g : 𝔾) (fa : 𝔞.Finite) (fb : 𝔟.Finite) (fc : 𝔠.Finite) (la : 𝔞 ⊆ 𝓢) (lb : 𝔟 ⊆ 𝓢) (lc : 𝔠 ⊆ 𝓢) :
    let M := cokernel Y mem; let I X 𝔞 := ideal₁ M.toSpace X (Prod.map id (g • ·) '' push Φ 𝔞) T
    (B.even h.algebra).image (B.odd (0, b ·) (x <| P ·)) (𝔞.map (γ g)) (𝔟.map (γ g)) (𝔠.map (γ g)) (t, T) = .ofReal c * M.G (I M.Γ 𝔞) (I M.Γ 𝔟 ⊔ I M.Z 𝔠) := by
  intro M I
  let N := B.even h.algebra
  have z := Space₂.isSub_relations (B := B) h.algebra fun l => h.snd_mem (mem l)
  have e := i.len_sup mT mb mem h k zero sub g (fb.union fa) fc (union_subset lb la) lc
  have e' := i.len_sup mT mb mem h k zero sub g fb fc lb lc
  dsimp only at e e'
  rw [Gens.map_union, N.ideal_union, push, image_union, image_union, ideal₁, iSup_union, sup_right_comm, Gauge.sup_left, sup_bot_eq, sup_right_comm,
    Gauge.sup_left M.G, sup_bot_eq, mul_add] at e
  exact (ENNReal.add_right_inj (N.len_ne_top (sup_le (N.isSub_Γ.ideal_le ((k.respects g).subset (lb.trans sub)))
    ((z.ideal_le ((k.respects g).subset (lc.trans sub))).trans (z.le _))))).1 (e.trans (congrArg (· + _) e'.symm))

end IsImage
end FormsAsCovers.Blur.Image
