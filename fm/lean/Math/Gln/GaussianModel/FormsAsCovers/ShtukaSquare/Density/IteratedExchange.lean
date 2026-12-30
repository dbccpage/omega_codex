import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Density.NearlyVanishing

noncomputable section

namespace FormsAsCovers.Blur.Dense
open GaussianFoundations.Laurent QuaternionForms Filter Topology Grand.Variety
open Set hiding mul_union
open Submodule (span subset_span)
open scoped Pointwise

variable {K F I : Type} [OpField K] [OpField F] [Consts K F] {θ ε : ℝ} {S : Set Site}

variable (K F I) in
structure Graded where
  l : Filter I
  κ : I → ℝ
  Γ : ℕ → I → Set F
  finite (t q) : (Γ t q).Finite
  sites : Set Site
  countable : sites.Countable
  stays (t) : Stays sites (Γ t)
  sec : ℝ → Set (I → F)
  mono : Monotone sec
  one_mem : 1 ∈ sec 0
  mul_mem {a b s t} : s ∈ sec a → t ∈ sec b → s * t ∈ sec (a + b)
  copy_mem (g : 𝔖) {a s} : s ∈ sec a → g • s ∈ sec a
  smul {a t : ℕ} {s} : 0 < t → s ∈ sec a → Lies sitesᶜ s → Inside K l κ (only s * Γ t) (Γ (a + t))
  ι : Type
  [fintype : Fintype ι]
  u : ι → I → F
  u_mem (j) : u j ∈ sec 1
  fixed (j) (g : 𝔖) : g • u j = u j
  generate {m : ℕ} : 0 < m → Inside K l κ (Γ (8 * m)) fun q => ⋃ j, (only (u j ^ (8 * m)) * Γ m) q

attribute [instance] Graded.fintype

def tolerance : ℝ := 26244⁻¹ ^ 2

theorem tolerance_pos : 0 < tolerance := by unfold tolerance; positivity

variable {X : Graded K F I}

theorem Graded.inside (X : Graded K F I) {s t : ℕ} (p : 0 < s) (l : s ≤ t) : Inside K X.l X.κ (X.Γ s) (X.Γ t) := by
  simpa [only_one, l] using X.smul (a := t - s) p (X.mono (Nat.cast_nonneg _) X.one_mem) (.of_fixed smul_one)

variable (X) in
structure Pairs extends Places F I where
  h : ℝ
  nonneg : 0 ≤ h
  sec_poles {a s} : 0 ≤ a → s ∈ X.sec a → toPlaces.Low (-(h * a)) 0 s
  pad_poles (t : ℕ) : toPlaces.Faint (-(h * t)) 0 fun q => span Kᵐᵒᵖ (X.Γ t q)
  Size : ℕ → Set F → Prop
  size_one (a) : Size a 1
  size_mul {a b A B} : Size a A → Size b B → (∀ x ∈ A, ∀ y ∈ B, x ⫫ y) → Size (a + b) (A * B)
  size_copy (g : 𝔖) {a A} : Size a A → Size a ((g • ·) '' A)
  finite {a A} : Size a A → A.Finite
  integral {a A} : Size a A → toPlaces.Faint 0 0 fun _ => A

namespace Pairs
variable (𝓩 : Pairs X)

structure NearCongruenceData (θ ε : ℝ) where
  τ : I → F
  σ : X.ι → I → F
  a : X.ι → F
  unit : IsUnit τ
  τ_mem : τ ∈ X.sec (1 / 8)
  σ_mem (j) : σ j ∈ X.sec (1 / 8)
  size : 𝓩.Size 1 (insert 1 (range a))
  low (j) : 𝓩.Low θ ε (X.u j * τ - (fun _ => a j) * σ j)

variable {𝓩} [Countable I]

theorem NearCongruenceData.exists_off (𝒯 : 𝓩.NearCongruenceData θ ε) (c : S.Countable) : ∃ 𝒯 : 𝓩.NearCongruenceData θ ε, Lies Sᶜ 𝒯.τ ∧ Lies Sᶜ 𝒯.σ ∧ Lies Sᶜ 𝒯.a := by
  obtain ⟨g, l⟩ := exists_copy_off (𝒯.τ, 𝒯.σ, 𝒯.a) c
  refine ⟨⟨g • 𝒯.τ, g • 𝒯.σ, g • 𝒯.a, 𝒯.unit.map (MulDistribMulAction.toMonoidHom _ g), X.copy_mem g 𝒯.τ_mem, fun j => X.copy_mem g (𝒯.σ_mem j), ?_, fun j => ?_⟩,
    (lies_prod.1 l).imp_right lies_prod.1⟩
  · have := 𝓩.size_copy g 𝒯.size
    rwa [image_insert_eq, smul_one, ← range_comp] at this
  · have := (𝒯.low j).copy g
    rwa [smul_sub, smul_mul', smul_mul', X.fixed] at this

variable (X) in
def products (S : Set Site) (B : Set F) (d : ℝ) : AddSubgroup (I → F) := .closure {x | ∃ b ∈ B, ∃ s ∈ X.sec d, Lies Sᶜ s ∧ (fun _ => b) * s = x}

theorem NearCongruenceData.binomial (𝒯 : 𝓩.NearCongruenceData θ ε) (θ0 : 0 < θ) (ε0 : 0 < ε) (ε1 : ε ≤ 1) (c : S.Countable) (p : ℕ) :
    ∃ T ∈ X.sec (p / 8), IsUnit T ∧ Lies Sᶜ T ∧ ∃ B, 𝓩.Size p B ∧ (∀ b ∈ B, Lies Sᶜ b) ∧ ∃ e : X.ι → ℤ → I → F, Lies Sᶜ e ∧ ∀ j (n : ℤ),
      X.u j ^ p * T - e j n ∈ products X S B (p / 8 + n) ∧ ∀ r, 𝓩.Low r (3 ^ p * ε ^ (n - (r + p * (2 * 𝓩.h)) / θ)) (e j n) := by
  have h0 := 𝓩.nonneg
  induction p with
  | zero =>
    refine ⟨1, by simpa using X.one_mem, isUnit_one, .of_fixed smul_one, 1, 𝓩.size_one 0, by rintro _ rfl; exact .of_fixed smul_one,
      fun _ n => if 0 ≤ (n : ℝ) then 0 else 1, .of_fixed fun g => by funext j n; simp only [Pi.smul_apply]; split_ifs <;> simp, fun j n => ?_⟩
    dsimp only; split_ifs with h
    · exact ⟨AddSubgroup.subset_closure ⟨1, rfl, 1, X.mono (by positivity) X.one_mem, .of_fixed smul_one, by ext; simp⟩, fun r => .of_norm (.of_forall fun _ => by simp; positivity)⟩
    refine ⟨by simp, fun r => ?_⟩
    obtain l | l := le_total r 0
    · exact (𝓩.sec_poles le_rfl X.one_mem).mono (by simpa) (by positivity)
    · exact .of_norm (.of_forall fun _ => by simpa using Real.one_le_rpow_of_pos_of_le_one_of_nonpos ε0 ε1 (z := n - r / θ) (by linarith [div_nonneg l θ0.le]))
  | succ p ih =>
    obtain ⟨T, mem, unit, oT, B, size, oB, e, oe, h⟩ := ih
    obtain ⟨S₁, c₁, le⟩ := exists_lies e
    obtain ⟨S₂, c₂, lB⟩ := exists_lies_all (𝓩.finite size).countable
    obtain ⟨⟨τ, σ, a, uτ, mτ, mσ, sN, low⟩, oτ, oσ, oa⟩ := 𝒯.exists_off (c.union (c₁.union c₂))
    dsimp only at oτ oσ oa
    have sub : (S ∪ (S₁ ∪ S₂))ᶜ ⊆ Sᶜ := compl_subset_compl.2 subset_union_left
    replace lB b (m : b ∈ B) : Lies (S ∪ (S₁ ∪ S₂)) b := (lB b m).mono (by tauto_set)
    have oN : ∀ x ∈ insert 1 (range a), Lies (S ∪ (S₁ ∪ S₂))ᶜ x := forall_mem_insert.2 ⟨.of_fixed smul_one, forall_mem_range.2 oa.apply⟩
    have oX (j) : Lies (S ∪ (S₁ ∪ S₂))ᶜ (X.u j * τ) := oτ.of fun g k => by rw [smul_mul', k, X.fixed]
    let Y (j) : I → F := (fun _ => a j) * σ j
    have oY (j) : Lies (S ∪ (S₁ ∪ S₂))ᶜ (Y j) := lies_pi.2 fun q => lies_mul (oa.apply j) ((oσ.apply j).apply q)
    have oE (j) : Lies (S ∪ (S₁ ∪ S₂))ᶜ (X.u j * τ - Y j) := (lies_prod.2 ⟨oX j, oY j⟩).of fun g k => by rw [smul_sub]; exact congr($k.1 - $k.2)
    have mul {b s x d d' D} (mb : b ∈ insert 1 (range a)) (ms : s ∈ X.sec d') (o : Lies (S ∪ (S₁ ∪ S₂))ᶜ s) (mx : x ∈ products X S B d) (l : d' + d ≤ D) :
        (fun _ => b) * s * x ∈ products X S (insert 1 (range a) * B) D := by
      refine (AddSubgroup.closure_le ((products X S _ D).comap (.mulLeft ((fun _ => b) * s)))).2 ?_ mx
      rintro _ ⟨b', m, s', n, o', rfl⟩
      refine AddSubgroup.subset_closure ⟨_, mul_mem_mul mb m, _, X.mono l (X.mul_mem ms n), lies_pi.2 fun q => lies_mul ((o.mono sub).apply q) (o'.apply q), funext fun q => ?_⟩
      exact (Apart.commute ⟨_, lB b' m, o.apply q⟩).mul_mul_mul_comm b (s' q)
    refine ⟨τ * T, X.mono (by push_cast; linarith) (X.mul_mem mτ mem), uτ.mul unit, lies_pi.2 fun q => lies_mul ((oτ.mono sub).apply q) (oT.apply q), insert 1 (range a) * B,
      add_comm 1 p ▸ 𝓩.size_mul sN size fun x m y n => .symm ⟨_, lB y n, oN x m⟩, by rintro _ ⟨x, m, y, n, rfl⟩; exact lies_mul ((oN x m).mono sub) (oB y n),
      fun j n => Y j * e j n + (X.u j * τ - Y j) * e j (n - 1), lies_pi.2 fun j => lies_pi.2 fun n => ?_, fun j n => ⟨?_, fun r => ?_⟩⟩
    · exact (lies_prod.2 ⟨(lies_prod.2 ⟨oY j, oE j⟩).mono sub, oe⟩).of fun g k => by
        rw [smul_add, smul_mul' g (Y j), smul_mul' g (_ - _)]; exact congr($k.1.1 * $k.2 j n + $k.1.2 * $k.2 j (n - 1))
    · have := (Apart.of_fixed (z := τ) (X.fixed j))
      have comm : Commute (X.u j) τ := funext fun q => ((this.apply q).symm.apply q).symm.commute
      convert sub_mem (add_mem (mul (D := (p + 1 : ℕ) / 8 + n) (.inr ⟨j, rfl⟩) (mσ j) (oσ.apply j) (h j n).1 (by push_cast; linarith))
        (mul (.inl rfl) (X.mul_mem (X.u_mem j) mτ) (oX j) (h j (n - 1)).1 (by push_cast; linarith))) (mul (.inr ⟨j, rfl⟩) (mσ j) (oσ.apply j) (h j (n - 1)).1 (by push_cast; linarith)) using 1
      rw [pow_succ', (comm.pow_left p).mul_mul_mul_comm, ← Pi.one_def]; simp only [Y]; noncomm_ring
    have pY : 𝓩.Low (-(2 * 𝓩.h)) 0 (Y j) := (((𝓩.integral sN).low fun _ => .inr ⟨j, rfl⟩).mul (𝓩.sec_poles (by norm_num) (mσ j))).mono (by linarith) (by simp)
    have pE : 𝓩.Low (-(2 * 𝓩.h)) 0 (X.u j * τ - Y j) := by
      rw [sub_eq_add_neg, ← add_zero (0 : ℝ)]
      exact .add ((𝓩.sec_poles (by norm_num) (X.mul_mem (X.u_mem j) mτ)).mono (by linarith) le_rfl) (by simpa [Places.Low] using pY)
    refine (((pY.mul ((h j n).2 (r + 2 * 𝓩.h))).mono (by linarith) le_rfl).add (pE.tensor (r := r) (.symm ⟨_, ((le.apply j).apply _).mono (by tauto_set), oE j⟩) (low j)
      ((h j (n - 1)).2 _) (((h j (n - 1)).2 (r + 2 * 𝓩.h - θ)).mono (by linarith) le_rfl))).mono le_rfl (le_of_eq ?_)
    set x := n - (r + (p + 1 : ℕ) * (2 * 𝓩.h)) / θ
    rw [show n - (r + 2 * 𝓩.h + p * (2 * 𝓩.h)) / θ = x by simp only [x]; push_cast; ring,
      show (n - 1 : ℤ) - (r + 2 * 𝓩.h + p * (2 * 𝓩.h)) / θ = x - 1 by simp only [x]; push_cast; ring,
      show (n - 1 : ℤ) - (r + 2 * 𝓩.h - θ + p * (2 * 𝓩.h)) / θ = x by simp only [x]; push_cast; field_simp; ring, Real.rpow_sub_one ε0.ne']
    field_simp; ring

variable (𝓩) in
def Reduces (S : Set Site) (m t t₀ : ℕ) (r ε : ℝ) : Prop := ∃ T ∈ X.sec m, IsUnit T ∧ Lies Sᶜ T ∧ ∃ B, 𝓩.Size (8 * m) B ∧ (∀ b ∈ B, Lies Sᶜ b) ∧
  ∃ Z, HasBoundedCard Z ∧ Stays Sᶜ Z ∧ 𝓩.Faint r ε Z ∧ Inside K X.l X.κ (only T * X.Γ t) ((fun _ => B) * X.Γ t₀ ⊔ Z * X.Γ t)

variable (𝒯 : 𝓩.NearCongruenceData θ tolerance) (θ0 : 0 < θ) (poles : 64 * 𝓩.h ≤ θ)
include 𝒯 θ0 poles

theorem NearCongruenceData.halve (c : S.Countable) (sub : X.sites ⊆ S) {m : ℕ} (big : 8 ≤ m * θ) : 𝓩.Reduces S m (8 * m) (4 * m) 2 (Fintype.card X.ι * (2 * m : ℝ)⁻¹) := by
  have m0 : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; norm_num at big)
  have le : tolerance ≤ 1 := by norm_num [tolerance]
  obtain ⟨T, mem, unit, oT, B, size, oB, e, oe, h⟩ := 𝒯.binomial θ0 tolerance_pos le c (8 * m)
  refine ⟨T, by simpa using mem, unit, oT, B, size, oB, fun q => range (e · m q), ⟨Fintype.card X.ι, fun q => ?_⟩,
    fun q => forall_mem_range.2 fun j => ((oe.apply j).apply _).apply q, Places.faint_range fun j => ((h j m).2 2).mono le_rfl ?_, ?_⟩
  · simpa using encard_image_le (e · m q) univ
  · calc _ ≤ 3 ^ (8 * m) * tolerance ^ (2⁻¹ * m : ℝ) := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge tolerance_pos le (by
            rw [le_sub_comm, div_le_iff₀ θ0]; push_cast; linarith [mul_le_mul_of_nonneg_left poles m.cast_nonneg])) (by positivity)
      _ = ((1 + 3) ^ m)⁻¹ := by
        rw [Real.rpow_mul_natCast tolerance_pos.le, tolerance, ← Real.rpow_natCast_mul (by positivity), pow_mul, ← mul_pow, ← inv_pow]; norm_num
      _ ≤ _ := inv_anti₀ (by positivity) (le_trans (by linarith [m.cast_nonneg (α := ℝ)]) (one_add_mul_le_pow (by norm_num) m))
  refine ((X.generate m0).mul (few_only_family T)).trans (.trans (.of_le fun q => (mul_iUnion ..).le) (.iUnion (A := fun j => only T * (only (X.u j ^ (8 * m)) * X.Γ m)) fun j => ?_))
  have comm : Commute (X.u j) T := funext fun q => (((Apart.of_fixed (z := T) (X.fixed j)).apply q).symm.apply q).symm.commute
  rw [← mul_assoc, ← only_mul, ← (comm.pow_left _).eq, ← sub_add_cancel (_ * T) (e j m)]
  refine (Inside.group K X.l X.κ _ _).add_mem ((AddSubgroup.closure_le _).2 ?_ (h j m).1) (((X.inside (t := 8 * m) m0 (by omega)).mul (few_only_family _)).trans (.of_le ?_))
  · rintro _ ⟨b, mb, s, ms, o, rfl⟩
    show Inside K _ _ _ _
    rw [only_mul, mul_assoc]
    refine (((X.smul (a := 2 * m) m0 (X.mono (by push_cast; linarith) ms) (o.mono (compl_subset_compl.2 sub))).trans (X.inside (t := 4 * m) (by omega) (by omega))).mul (few_only_family _)).trans (.of_le ?_)
    exact le_sup_of_le_left fun q => mul_subset_mul_right (singleton_subset_iff.2 mb)
  · exact le_sup_of_le_right fun q => mul_subset_mul_right (singleton_subset_iff.2 ⟨j, rfl⟩)

theorem NearCongruenceData.reduces (c : S.Countable) (sub : X.sites ⊆ S) {m : ℕ} (big : 8 ≤ m * θ) (j : ℕ) (small : 𝓩.h * (2 ^ j * m : ℕ) ≤ 1) :
    𝓩.Reduces S (2 ^ j * m) (4 * (2 ^ j * m)) (4 * m) 1 (Fintype.card X.ι * ((m : ℝ)⁻¹ - ((2 ^ j * m : ℕ) : ℝ)⁻¹)) := by
  induction j with
  | zero => exact ⟨1, X.mono (by positivity) X.one_mem, isUnit_one, .of_fixed smul_one, 1, 𝓩.size_one _, by rintro _ rfl; exact .of_fixed smul_one, fun _ => ∅,
      hasBoundedCard_const finite_empty, nofun, fun δ d => .of_forall fun _ => ⟨0, by simpa using d.le, by simp⟩, .of_le (le_sup_of_le_left (by rw [pow_zero, one_mul]; rfl))⟩
  | succ j ih =>
    have large : 8 ≤ (2 ^ j * m : ℕ) * θ := big.trans (by gcongr; exact Nat.le_mul_of_pos_left _ (by positivity))
    rw [pow_succ', mul_assoc] at small ⊢
    generalize 2 ^ j * m = k at *
    have k0 : 0 < k := Nat.pos_of_ne_zero (by rintro rfl; norm_num at large)
    replace small : 𝓩.h * k ≤ 1 := by push_cast at small; linarith
    obtain ⟨T', mem', unit', oT', B', size', oB', Z', few', oZ', faint', h'⟩ := ih small
    obtain ⟨S₁, c₁, lB⟩ := exists_lies_all (𝓩.finite size').countable
    obtain ⟨S', sub', c', on⟩ := exists_stays ((few_only_family T').union few').finite (c.union c₁)
    obtain ⟨sub', sub₁⟩ := union_subset_iff.1 sub'
    obtain ⟨T, mem, unit, oT, B, size, oB, Z, few, oZ, faint, h⟩ := 𝒯.halve θ0 poles c' (sub.trans sub') large
    have l := compl_subset_compl.2 sub'
    have sB : Stays S'ᶜ fun _ : I => B := fun _ => oB
    have fB : HasBoundedCard fun _ : I => B := hasBoundedCard_const (𝓩.finite size)
    refine ⟨T' * T, X.mono (by push_cast; linarith) (X.mul_mem mem' mem), unit'.mul unit, lies_pi.2 fun q => lies_mul (oT'.apply q) ((oT.mono l).apply q), B * B',
      (by ring : 8 * k + 8 * k = 8 * (2 * k)) ▸ 𝓩.size_mul size size' fun x m y n => .symm ⟨S', (lB y n).mono sub₁, oB x m⟩,
      by rintro _ ⟨x, m, y, n, rfl⟩; exact lies_mul ((oB x m).mono l) (oB' y n), only T' * Z ⊔ Z' * fun _ => B, ((few_only_family _).mul few).union (few'.mul fB),
      ((stays_only oT').mul (oZ.mono l)).union (oZ'.mul (sB.mono l)), ?_, ?_⟩
    · refine ((((𝓩.sec_poles k.cast_nonneg mem').mul_faint faint).weaken (by linarith) le_rfl).union (faint'.mul (𝓩.integral size) few')).weaken (by simp) (le_of_eq ?_)
      push_cast; ring
    rw [only_mul, mul_assoc, show 4 * (2 * k) = 8 * k by ring]
    refine (h.mul (few_only_family T')).trans ?_
    rw [mul_union, ← mul_assoc, ← mul_assoc, Stays.comm (fun q a m => on q a (.inl m)) sB, mul_assoc]
    refine .union ((h'.mul fB).trans ?_) (.of_le (le_sup_of_le_right fun q => mul_subset_mul_right subset_union_left))
    rw [mul_union, ← mul_assoc, ← mul_assoc, ← Stays.comm (A := Z') (fun q a m => on q a (.inr m)) sB]
    exact .union (.of_le le_sup_left) (((X.inside (t := 8 * k) (by omega) (by omega)).mul (few'.mul fB)).trans
      (.of_le (le_sup_of_le_right fun q => mul_subset_mul_right subset_union_right)))

end Pairs
end FormsAsCovers.Blur.Dense
