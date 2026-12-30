import Gln.GaussianModel.RankTwo.Lift.BoundedDegreeSystems.Properties.ConstantFactor

noncomputable section
namespace RankTwoForms.Lift
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField Set

variable {K : Lin} [Tensor K] [ValuedField K] {P : Type}

namespace Amb
section
variable (N N' V : Amb K P) (w γ : Weight P) (𝒰 : Set (Set P)) (κ κ' a b H ε : ℝ)

def LowerHalf : Prop := ∀ ⦃k θ X⦄, k ∈ Icc 0 H → k ≤ min a b → θ ∈ Icc 0 H → X ≤ N.source → N.source ≲ X →
  diagonal a b k + (a - k) * (b - k) * (θ - N.share w θ X) ≤ N.colen κ X + (a + b) * k * N.share γ k X + ε

def UpperHalf : Prop := ∀ ⦃U m k⦄, U ∈ 𝒰 → k ∈ Icc 0 H → k ≤ min a b → m ∈ Icc 0 k → ∃ I ≤ N.source, N.source ≲ I ∧
  N.share (w.restrict U) m I ≤ ε ∧ N.share γ k I ≤ ε ∧ N.colen κ I ≤ diagonal a b k + w.prob U * (a * b * m + diagonal a b (k - m) - diagonal a b k) + ε

structure Below (X X' : K.Mod Unit) : Prop where
  le : X' ≤ N'.source
  within : N'.source ≲ X'
  share : ∀ v ∈ ({w, γ} : Set _), ∀ θ ∈ Icc 0 H, N'.share v θ X' ≤ N.share v θ X + ε

def Passes : Prop := ∀ ⦃X J⦄, X ≤ N.source → N.source ≲ X → Lies V.sitesᶜ X → J ≤ (N * V).source → (N * V).source ≲ J →
  ∃ X' J', N.Below N' w γ H ε X X' ∧ (N * V).Below (N' * V) w γ H ε J J' ∧ Lies V.sitesᶜ X' ∧ N'.colen κ' X' ≤ N.colen κ X + ε ∧
    len (X' * V.source) J' / (κ' * (N' * V).rank) ≤ len (X * V.source) J / (κ * (N * V).rank)

end

variable {N N' M V Q : Amb K P} {w γ : Weight P} {𝒰 : Set (Set P)} {κ κ' a b A H ε ε' e : ℝ} {Γ X Z : K.Mod Unit}

theorem LowerHalf.of_passes (h : N'.LowerHalf w γ κ' a b H ε) (p : N.Passes N' V w γ κ κ' H e) (s : V.sites = ∅) (A : a ≤ H) (B : b ≤ H)
    (e0 : 0 ≤ e) (le : ε + (1 + 3 * H ^ 2) * e ≤ ε') : N.LowerHalf w γ κ a b H ε' := fun k θ X i m t l x => by
  obtain ⟨X', -, f, -, -, c, -⟩ := p l x (by simpa [s] using lies_univ X) le_rfl (by within)
  have := h i m t f.le f.within
  obtain ⟨⟨_, _⟩, _, _⟩ := And.intro (le_min_iff.1 m) i
  have u : 0 ≤ (a - k) * (b - k) := by nlinarith
  have v : 0 ≤ (a + b) * k := by nlinarith
  have : (a - k) * (b - k) + (a + b) * k ≤ 3 * H ^ 2 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left (f.share w (by simp) θ t) u, mul_le_mul_of_nonneg_left (f.share γ (by simp) k i) v]

theorem Matches.of_passes (h : N'.Matches V γ κ' a b A H ε) (p : N.Passes N' V w γ κ κ' H e) (a' : a ≤ H) (b' : b ≤ H) (A' : A ∈ Icc 0 H)
    (e0 : 0 ≤ e) (le : ε + (H + 6 * H ^ 3) * e ≤ ε') : N.Matches V γ κ a b A H ε' := fun k X J i m l x o l' j => by
  obtain ⟨X', J', f, g, o', c, d⟩ := p l x o l' j
  have h := h i m f.le f.within o' g.le g.within
  obtain ⟨⟨_, _⟩, ⟨_, _⟩, _, _⟩ := And.intro (le_min_iff.1 m) (And.intro i A')
  have : 0 ≤ a := by linarith
  have : 0 ≤ b := by linarith
  have : 0 ≤ H := by linarith
  grw [c, d, g.share γ (by simp) k i] at h
  have : (A + (a + b) * ((a + b + A) * k)) * e ≤ (H + (H + H) * ((H + H + H) * H)) * e := by gcongr
  linarith

theorem Valid.share_move_fixed (n : N.Valid) {g : Equiv.Perm Site} (f : ∀ s ∈ N.sites, g s = s) (v θ X) : N.share v θ (move g X) = N.share v θ X := by
  rw [share, share, ← v.lenShare_move g _ X]; congr 2 with z : 1
  simp [vanish, Lies.fixed n.lies f, On.fixed (n.kernel_on z) f]

theorem passes_mul (n : N.Valid) (m : M.Valid) (v : V.Valid) (d : Disjoint N.sites V.sites) (d' : Disjoint (N * V).sites M.sites) (k : 0 < κ)
    (k' : 0 < κ') (l : Γ ≤ M.source) (o : Lies (N * V).sitesᶜ Γ) (r : κ * rk (span Γ) = κ' * M.rank) (lz : Z ≤ (N * M).source)
    (oz : Lies V.sitesᶜ Z) (wz : (N * M).source ≲ N.source * Γ ⊔ Z) (sz : ∀ u ∈ ({w, γ} : Set _), (N * M).share u H Z ≤ e)
    (fill : (N * M).colen κ' (N.source * Γ ⊔ Z) ≤ e) : N.Passes (N * M) V w γ κ κ' H e := by
  have nv := n.mul v d; have nm := n.mul m (by sites); have := n.rank_pos; have := m.rank_pos; have := v.rank_pos
  have fr : frk Γ = κ' * M.rank / κ := by rw [freeRk_eq Γ (.of_le (l.trans m.integral)), ← r]; field_simp
  obtain ⟨S, i, cS, oΓ⟩ := Lies.exists_countable o
  intro X J lx wx ox lj wj
  wlog off : Lies (S ∪ M.sites)ᶜ (X.prod J) generalizing X J
  · obtain ⟨T, cT, dT, t⟩ := exists_lies_union (N * V).sites (X.prod J)
    obtain ⟨g, s, a⟩ := exists_spare Unit nv.countable cT (cS.union m.countable) dT
    have f := s.fix (); have f' : ∀ s ∈ N.sites, g () s = s := fun _ h => f _ (.inl h)
    have f'' : ∀ s ∈ V.sites, g () s = s := fun _ h => f _ (.inr h)
    obtain ⟨X', J', x, j, h⟩ := @this (move (g ()) X) (move (g ()) J) (Lies.fixed n.lies f' ▸ (move _).mono lx) (Lies.fixed n.lies f' ▸ wx.move _)
      (Lies.mono (Lies.image ox (g ())) (by rintro _ ⟨s, h, rfl⟩ k; exact h ((g ()).injective (f'' _ k) ▸ k))) (Lies.fixed nv.lies f ▸ (move _).mono lj) (Lies.fixed nv.lies f ▸ wj.move _)
      (by rw [← Lax.map_prod]; have := a (); exact Lies.mono (Lies.copy t f) (by sites))
    refine ⟨X', J', ⟨x.1, x.2, by simpa only [n.share_move_fixed f'] using x.3⟩, ⟨j.1, j.2, by simpa only [nv.share_move_fixed f] using j.3⟩, ?_⟩
    rwa [colen.eq_1 N, ← len_move (g ()) _ X, ← len_move (g ()) _ J, move_mul_eq, Lies.fixed n.lies f', Lies.fixed v.lies f'']
  have l₁ : X * Γ ≤ X * M.source := by gcongr
  have l₂ : X * M.source ≤ (N * M).source := by amb
  have l₃ : J * M.source ≤ (N * M * V).source := by rw [mul_right_comm N]; amb
  have l₄ : Z * V.source ≤ (N * M * V).source := by amb
  have w₁ : N.source * Γ ≲ X * Γ := wx.mul (by within)
  have w₂ : (N * M * V).source ≲ J * M.source := by rw [mul_right_comm N]; exact wj.mul (by within)
  have w₃ : X * V.source ≲ J := .trans (.of_le (by amb)) wj
  have w₄ : X * V.source * Γ ≲ J * Γ := w₃.mul (by within)
  refine ⟨X * Γ ⊔ Z, J * M.source ⊔ Z * V.source, ⟨sup_le (l₁.trans l₂) lz, wz.trans (by within), fun u h θ t => ?_⟩,
    ⟨sup_le l₃ l₄, by within, fun u h θ t => ?_⟩, by sites, ?_, ?_⟩
  · grw [share_le_of_le_sup u (N * M) θ (sup_le_sup_right l₁ Z), share_mul_source u N M θ X, ← sz u h, share_mono u t.2 le_rfl nm lz]
  · grw [share_sup_le u (N * M * V) θ _ _, share_mul_source u (N * M) V θ Z, mul_right_comm N, share_mul_source u (N * V) M θ J, ← sz u h,
      share_mono u t.2 le_rfl nm lz]
  · grw [← fill, colen, len_triangle _ _ (X * Γ ⊔ Z) wz, len_sup_right _ _ Z w₁, len_mul_left _ X Γ wx, fr]
    · apply le_of_eq; simp only [colen, mul_rank]; field_simp; ring
    all_goals exact (mul_pos k' nm.rank_pos).le
  · have : J * Γ ≤ J * M.source := by gcongr
    simp only [mul_rank]
    grw [sup_mul_eq, mul_right_comm X, len_sup_right _ _ _ (w₄.trans_le this), len_mono_right _ this w₄, len_mul_left _ J Γ w₃, fr]
    apply le_of_eq; field_simp

theorem IsConst.passes (q : Q.IsConst) (n : N.Valid) (v : V.Valid) (d : Disjoint N.sites V.sites) (d' : Disjoint (N * V).sites Q.sites) (k : 0 < κ) :
    N.Passes (N * Q) V w γ κ κ H 0 :=
  passes_mul (Z := ⊥) n q.valid v d d' k k le_rfl (by sites) (by rw [q.rank]) bot_le (by sites) (.of_le le_sup_left) (by simp) (by simp [colen])

theorem LowerHalf.mul_const (h : N.LowerHalf w γ κ a b H ε) (n : N.Valid) (q : Q.IsConst) (d : Disjoint N.sites Q.sites) :
    (N * Q).LowerHalf w γ κ a b H ε := fun _ _ _ i m t l x => by
  obtain ⟨Y, s⟩ := q.exists_stands n d l
  simpa only [s.share, (s.colen x).2] using h i m t s.le (s.colen x).1

theorem UpperHalf.of_const (h : (N * Q).UpperHalf w γ 𝒰 κ a b H ε) (n : N.Valid) (q : Q.IsConst) (d : Disjoint N.sites Q.sites) :
    N.UpperHalf w γ 𝒰 κ a b H ε := fun _ _ _ u i m t => by
  obtain ⟨I, l, x, h⟩ := h u i m t
  obtain ⟨Y, s⟩ := q.exists_stands n d l
  exact ⟨Y, s.le, (s.colen x).1, by simpa only [s.share, (s.colen x).2] using h⟩

theorem UpperHalf.mul_const (h : N.UpperHalf w γ 𝒰 κ a b H ε) (n : N.Valid) (q : Q.IsConst) (d : Disjoint N.sites Q.sites) :
    (N * Q).UpperHalf w γ 𝒰 κ a b H ε := fun _ _ _ u i m t => by
  obtain ⟨I, l, x, h⟩ := h u i m t
  obtain ⟨Y, l, y, o, c, s⟩ := n.exists_off q.valid.countable d.symm l x
  refine ⟨Y * Q.source, by amb, y.mul (by within), ?_⟩
  rwa [share_mul_source _ N Q _ Y, share_mul_source _ N Q _ Y, s, s, q.colen_mul n d y o, colen, c]

theorem Maximum.mul_const (h : N.Maximum w γ 𝒰 H ε) (n : N.Valid) (q : Q.IsConst) (d : Disjoint N.sites Q.sites) : (N * Q).Maximum w γ 𝒰 H ε :=
  fun U u t i _ l => let ⟨Y, s⟩ := q.exists_stands n d l; by simpa only [s.share] using h U u t i Y s.le

end Amb
end RankTwoForms.Lift
