import Gln.GaussianModel.RankTwo.Lift.BoundedDegreeSystems.Properties.MatchedDegrees

noncomputable section
namespace RankTwoForms.Lift
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField
open Set hiding diagonal

variable {K : Lin} [Tensor K] [ValuedField K] {P : Type} {N F V Q : Amb K P} {X Y R J : K.Mod Unit} {S : Set Site} {A M ε θ : ℝ} {i : Bool}

namespace Kit.Data
variable {𝒦 : Kit.Data K P}

structure Scene (𝒦 : Kit.Data K P) (A M ε : ℝ) (i : Bool) (S : Set Site) (N F V Q : Amb K P) : Prop where
  boundedDegreeHypotheses₂ : 𝒦.BoundedDegreeHypotheses A M ε
  knife : 𝒦.Knife A M ε i S V
  frame : 𝒦.Frame N
  frame' : 𝒦.Frame (N * F)
  gen : F.gen ≤ N.gen
  valid : N.Valid ∧ F.Valid ∧ V.Valid ∧ Q.IsConst
  apart : Disjoint N.sites F.sites ∧ (N * F).sites ⊆ S ∧ Disjoint S V.sites ∧ Q.sites ⊆ F.sites ∪ (S ∪ V.sites)ᶜ
  newton : ∃ J, F.Newton V 𝒦.w 𝒦.γ (S ∪ V.sites) (F.deg i / A) 𝒦.H (𝒦.H * (2 * 𝒦.slack ^ 3)) Q.source J

theorem BoundedDegreeHypotheses.exists_scene (h : 𝒦.BoundedDegreeHypotheses A M ε) (i) (n : 𝒦.Late N) (f : 𝒦.Plain F) (g : F.gen ≤ N.gen) (d : Disjoint N.sites F.sites)
    (m : 𝒦.Frame (N * F)) (X : K.Mod Unit) (c : S.Countable) : ∃ A T V Q, S ⊆ T ∧ Lies T X ∧ 𝒦.Scene A M ε i T N F V Q := by
  have vn := h.plain_valid n.plain; have vf := h.plain_valid f
  obtain ⟨T, t, x⟩ := exists_lies X
  have c := (vn.countable.union vf.countable).union (c.union t)
  obtain ⟨A, V, lo, hi, k⟩ := h.exists_knife i c
  have h : 𝒦.BoundedDegreeHypotheses A M ε := { h with le_A := lo, le_M := hi }
  have sz := m.size_le
  rw [Amb.mul_size] at sz
  obtain ⟨u, J, w⟩ := h.exists_newton k f (by linarith [vf.deg_le_tot i, F.tot_le_size, vn.size_nonneg]) (by sites) (c.union k.valid.countable) le_rfl
  obtain ⟨U, s, cU, o⟩ := Lies.exists_countable w.lies
  have e : F.count * (2 * 𝒦.slack ^ 3) ≤ 𝒦.H * (2 * 𝒦.slack ^ 3) := by
    have := h.slack_pos; gcongr; linarith [F.size_eq, vf.tot_nonneg, vn.size_nonneg]
  exact ⟨A, _, V, .const U u, by sites, by sites, h, k, n.frame (by linarith [vf.size_nonneg]), m, g,
    ⟨vn, vf, k.valid, Amb.isConst_const cU o (w.le.trans vf.integral) (w.rank ▸ vf.rank_pos)⟩, ⟨d, subset_union_left, k.disjoint, s⟩, J,
    { w with deficit := w.deficit.trans e, share v m := (w.share v m).trans e }⟩

namespace Scene
section
variable (s : 𝒦.Scene A M ε i S N F V Q)
include s

theorem le : Q.source ≤ F.source := s.newton.elim fun _ w => w.le

theorem rank : rk (span Q.source) = F.rank := s.newton.elim fun _ w => w.rank

theorem rank_eq : Q.rank = F.rank := s.valid.2.2.2.rank.trans s.rank

theorem deficit (t : θ ≤ 𝒦.H) : F.deficit 𝒦.w θ Q.source ≤ 𝒦.H * (2 * 𝒦.slack ^ 3) :=
  s.newton.elim fun _ w => (Amb.deficit_mono _ t le_rfl s.valid.2.1 w.le).trans w.deficit

theorem source_eq (G : Amb K P) : (N * V * G).source = N.source * G.source := by simp only [Amb.mul_source, s.knife.source, mul_one]

theorem fits : ∃ a, 𝒦.Exceeds (N * V) a ∧ 𝒦.Fits (N * V * Q) (a true) (a false) M ε := by
  have ⟨_, _, _, _⟩ := s.apart
  exact (s.boundedDegreeHypotheses₂.fits_knife s.knife s.frame (by sites)).imp fun _ f => ⟨f.1, f.2.mul_const s.valid.2.2.2 (by sites)⟩

theorem lower {Z} (p : θ ∈ Icc 0 𝒦.H) (l : Z ≤ (N * V * Q).source) (w : (N * V * Q).source ≲ Z) :
    (N.deg i + A) * N.deg (!i) * (θ - (N * V * Q).share 𝒦.w θ Z) ≤ 𝒦.length (N * V * Q) (N * V * Q).source Z + M ^ 3 * ε := by
  have ⟨_, _, _, _⟩ := s.apart
  obtain ⟨a, x, f⟩ := s.fits
  have v := x.vol (s.valid.1.mul s.knife.valid (by sites))
  simp only [Amb.mul_vol _ _ i, s.knife.deg, s.knife.deg', add_zero] at v
  linarith [f.lower_points (s := (N * V * Q).share 𝒦.w θ Z) 0 (s.boundedDegreeHypotheses₂.depth p) l w (by simp),
    mul_le_mul_of_nonneg_right v (sub_nonneg.2 (Amb.share_le_depth 𝒦.w _ θ Z f.valid l p.1))]

theorem deg_mem : F.deg i ∈ Icc 0 𝒦.H :=
  ⟨s.valid.2.1.deg_nonneg i, (le_add_of_nonneg_left (s.valid.1.deg_nonneg i)).trans (s.boundedDegreeHypotheses₂.deg_mem s.frame' i).2⟩

theorem share_le (v) {Z} (l : Z ≤ (N * V * F).source) (t : 0 ≤ θ) :
    (N * V * Q).share v θ ((N * V * Q).source ⊓ Z) ≤ (N * V * F).share v θ Z + F.deficit v θ Q.source := by
  have ⟨_, _, _, _⟩ := s.apart; have ⟨n, f, b, q⟩ := s.valid
  have nv := n.mul b (by sites)
  linarith [Amb.share_const_le v (N * V) F Q θ (_ ⊓ Z) s.rank_eq nv f q (by sites) s.le inf_le_left t,
    (N * V * F).share_le_share v θ (inf_le_right (a := (N * V * Q).source)) (nv.mul f (by sites)) l]

theorem exists_rate (l : Y ≤ N.source) (y : Lies (S \ F.sites) Y) (r : R ∈ Icc (twist θ (N * F).source) (N * F).source) (o : Lies S R) (p : θ ∈ Icc 0 𝒦.H) :
    ∃ t ∈ Icc (0 : ℝ) 99⁻¹, F.deg i = t * A ∧ ∃ Z ≤ (N * V * Q).source, (N * V * Q).source ≲ Z ∧
      (∀ v ∈ ({𝒦.w, 𝒦.γ} : Set _), (N * V * Q).share v θ Z ≤ (N * F).share v θ R + 𝒦.slack / 2 + F.deficit v θ Q.source) ∧
      𝒦.length (N * F) (Y * Q.source) R + t * 𝒦.length (N * V * Q) (Y * Q.source) Z ≤ 𝒦.length (N * F) (Y * F.source) R := by
  have ⟨d, _, _, _⟩ := s.apart; have ⟨n, f, b, q⟩ := s.valid; have h := s.boundedDegreeHypotheses₂
  obtain ⟨J, w⟩ := s.newton
  have := w.le; have := w.le'; have := w.lies'
  have a : 0 < A := by linarith [h.sizes.1, h.one_le]
  have nf := n.mul f d; have fv := f.mul b (by sites)
  refine ⟨F.deg i / A, ⟨div_nonneg s.deg_mem.1 a.le, (div_le_iff₀ a).2 (by linarith [s.deg_mem.2, h.sizes.1])⟩, by field_simp,
    (N * V * Q).source ⊓ (Y * J ⊔ R), inf_le_left, .inf (by within) ⟨θ, le_sup_of_le_right (le_trans ?_ r.1)⟩, fun v m => ?_, ?_⟩
  · rw [s.source_eq, Amb.mul_source]; gcongr
  · have l₁ : Y * J ≤ (N * F * V).source := by rw [mul_assoc, Amb.mul_source]; gcongr
    have l₂ : R ≤ (N * F * V).source := by rw [Amb.mul_source, s.knife.source, mul_one]; exact r.2
    have x := s.share_le v (mul_right_comm N F V ▸ sup_le l₁ l₂) p.1
    have y := Amb.share_mul_le_right v N (F * V) θ Y J n fv (by sites) l w.le'
    have z := Amb.share_mul_source v (N * F) V θ R nf b (by sites) r.2
    rw [mul_right_comm N V F] at x; rw [← mul_assoc] at y; rw [s.knife.source, mul_one] at z
    have ⟨_, _⟩ := h.cube_le 1
    linarith [h.slack_pos, Amb.share_sup_le v _ θ _ _ (nf.mul b (by sites)) l₁ l₂, w.share v m, Amb.share_mono v p.2 le_rfl fv w.le']
  · have := div_le_div_of_nonneg_right (w.len_le (X := Y) (R := R) (by sites) (by sites)
      (le_trans (twist_le_twist p.2 (by rw [Amb.mul_source]; gcongr)) r.1)) (h.fits s.frame').choose_spec.2.scale_pos.le
    refine le_of_eq_of_le ?_ this
    rw [length, length, inf_comm, len_inf_of_le (by rw [s.source_eq]; gcongr)]
    simp only [Amb.mul_gen, Amb.mul_rank, q.gen, s.knife.gen, max_eq_left s.gen, Nat.max_zero, s.rank_eq]; ring

theorem cut (z : F.deg (!i) = 0) (p : θ ∈ Icc 0 𝒦.H) (l : X ≤ (N * F).source) (x : Lies S X) :
    𝒦.dim (N * F) θ (X ⊔ N.source * Q.source) ≤ θ * N.vol + F.deg i * N.deg (!i) * (N * F).share 𝒦.w θ X + 𝒦.η := by
  have ⟨_, _, _, _⟩ := s.apart; have ⟨n, _, _, _⟩ := s.valid; have h := s.boundedDegreeHypotheses₂
  have ⟨_, _, _, _, _, _⟩ := h.errors
  have ⟨_, ex, f⟩ := h.fits s.frame'; have ⟨_, _⟩ := h.cube_le 1; have q := h.depth p; have w := 𝒦.source_within_zero (N * F) θ
  have lz : 𝒦.zero (N * F) θ ≤ _ := zero_le p.1
  have lu : N.source * Q.source ≤ (N * F).source := by rw [Amb.mul_source]; gcongr; exact s.le
  obtain ⟨t, ⟨t0, t1⟩, e, Z, a, b, sh, key⟩ := s.exists_rate le_rfl (by sites) ⟨le_sup_of_le_right (𝒦.twist_le_zero _ θ), sup_le l lz⟩
    (by rw [zero]; sites [f.rel_on]) p
  have r := s.lower p a b
  have c : (N * V * Q).share 𝒦.w θ Z ≤ (N * F).share 𝒦.w θ X + 𝒦.slack := by
    linarith [sh 𝒦.w (by simp), s.deficit p.2, (f.share_zero q).1, Amb.share_sup_le 𝒦.w _ θ _ _ f.valid l lz]
  have d := (f.dim_le q).trans (add_le_add (h.mul_vol_le ex s.frame' p) le_rfl)
  simp only [Amb.mul_vol _ _ i, z, e, s.source_eq] at r d
  have ⟨f0, _⟩ := s.deg_mem; have ⟨b0, _⟩ := h.deg_mem s.frame !i; have := h.slack_pos; have := h.one_le
  have c₁ := mul_le_mul_of_nonneg_left c (mul_nonneg f0 b0)
  have c₂ : F.deg i * N.deg (!i) * 𝒦.slack ≤ 𝒦.H * 𝒦.H * 𝒦.slack := by gcongr
  rw [e] at c₁ c₂
  rw [dim, 𝒦.length_split l w] at d
  rw [← Amb.mul_source N F] at key
  rw [dim, length, sup_comm, len_sup_eq _ _ _ (by within), add_div, ← length, ← length, N.vol_eq i, e]
  linarith [mul_le_mul_of_nonneg_left r t0, mul_le_mul_of_nonneg_right t1 (by linarith : 0 ≤ M ^ 3 * ε), h.slack_le 2,
    mul_nonneg t0 (mul_nonneg (mul_nonneg (n.deg_nonneg i) (n.deg_nonneg !i)) (sub_nonneg.2 (Amb.share_le_depth 𝒦.w _ θ Z s.fits.choose_spec.2.valid a p.1)))]

end

variable (s : 𝒦.Scene A M ε true S N F V Q) (z : F.deg false = 0) (t1 : 1 ≤ θ) (wide : ∀ i, 2 * θ ≤ N.deg i)
include s z t1 wide

omit s z in
theorem mem_mul {G : Amb K P} (g : G.Valid) : θ ∈ Icc 0 (min ((N * G).deg true) ((N * G).deg false)) :=
  mem_min t1 fun i => le_add_of_le_of_nonneg (wide i) (g.deg_nonneg i)

omit z in
theorem depth : θ ∈ Icc 0 𝒦.H := ⟨by linarith, by linarith [wide true, (s.boundedDegreeHypotheses₂.deg_mem s.frame true).2]⟩

theorem gauss_deficit : F.deficit 𝒦.γ θ Q.source ≤ 2 * 𝒦.slack := by
  have ⟨_, i, _, _⟩ := s.apart; have ⟨n, g, b, q⟩ := s.valid; have h := s.boundedDegreeHypotheses₂
  have ⟨_, _, _, _, _, _⟩ := h.errors
  have p := s.depth t1 wide; have m := h.depth p
  have f := h.fits_knife s.knife s.frame' i
  have k := mem_mul t1 wide (b.mul g (by sites))
  rw [mul_right_comm] at f; rw [← mul_assoc] at k
  obtain ⟨a, x, f⟩ := f
  have w := 𝒦.source_within_zero (N * V * F) θ
  have lz : 𝒦.zero (N * V * F) θ ≤ _ := zero_le p.1
  have lu : (N * V * Q).source ≤ (N * V * F).source := by rw [s.source_eq, s.source_eq]; gcongr; exact s.le
  have r := s.lower (Z := _ ⊓ 𝒦.zero (N * V * F) θ) p inf_le_left (by within)
  have ρ := h.slack_pos; have o := h.one_le; have ⟨A1, _, _⟩ := h.sizes
  have sh : (N * V * Q).share 𝒦.w θ ((N * V * Q).source ⊓ 𝒦.zero (N * V * F) θ) ≤ 4 * 𝒦.H * 𝒦.slack ^ 3 := by
    linarith [s.share_le 𝒦.w lz p.1, s.deficit p.2, (f.share_zero m).1, le_mul_of_one_le_left (pow_pos ρ 3).le o]
  have e (X Y) : 𝒦.length (N * V * Q) X (X ⊓ Y) = 𝒦.length (N * V * F) X Y := by simp [length, len_inf, q.gen, s.knife.gen, s.gen, s.rank_eq]
  have d := f.dim_le m
  rw [e] at r; rw [dim, 𝒦.length_split lu w] at d
  by_contra! big
  rw [Amb.deficit_eq, ← Amb.share_source_mul 𝒦.γ (N * V) F θ Q.source (n.mul b (by sites)) g (by sites) s.le, ← Amb.mul_source] at big
  have := f.sq_le (s := 𝒦.slack) (by linarith) ⟨t1, (x.mem k).2⟩ (sup_le lu lz) (by within) h.slack_pos.le
    (by linarith [(f.share_zero m).2, Amb.share_sup_le 𝒦.γ _ θ _ _ f.valid lu lz])
  have c₁ := mul_le_mul_of_nonneg_left (h.vol_le x f.valid) p.1
  have c₂ := mul_le_mul_of_nonneg_right x.tot.1 (sq_nonneg 𝒦.slack)
  simp only [Amb.vol, Amb.tot, Amb.mul_deg, s.knife.deg, show V.deg false = 0 from s.knife.deg', z, Bool.not_true] at r c₁ c₂
  have ⟨_, _⟩ := p; have ⟨_, _⟩ := s.deg_mem; have ⟨_, _⟩ := h.deg_mem s.frame false; have ⟨_, _⟩ := h.deg_mem s.frame true
  have A0 : 0 ≤ A := by linarith
  have c₃ : (N.deg true + A) * N.deg false * (4 * 𝒦.H * 𝒦.slack ^ 3) ≤ 2 * A * 𝒦.H * (4 * 𝒦.H * 𝒦.slack ^ 3) := by gcongr ?_ * ?_ * _; linarith
  have c₄ : θ * (N.deg true + A + F.deg true + N.deg false + 1) * 𝒦.slack ^ 3 ≤ 𝒦.H * (2 * A) * 𝒦.slack ^ 3 := by gcongr ?_ * ?_ * _; linarith
  linarith [h.le_mul_sq, (by gcongr : θ * F.deg true * N.deg false ≤ 𝒦.H * 𝒦.H * 𝒦.H), (by gcongr : θ ^ 3 ≤ 𝒦.H ^ 3),
    pow_le_pow_right₀ o (by norm_num : 3 ≤ 4), one_le_pow₀ (n := 3) o, (by positivity : 0 ≤ (N.deg true + F.deg true + N.deg false) * 𝒦.slack ^ 2),
    mul_le_mul_of_nonneg_left sh (by positivity : 0 ≤ (N.deg true + A) * N.deg false), mul_le_mul_of_nonneg_left (h.cube_le 1).1 A0,
    mul_le_mul_of_nonneg_left (h.cube_le 2).1 A0]

theorem cut' (l : X ≤ (N * F).source) (x : Lies S X) : 𝒦.gauss (N * F) θ (X ⊔ N.source * Q.source) +
    F.deg true * (θ - (N * F).share 𝒦.γ θ X) ^ 2 / 4 ≤ 𝒦.gauss (N * F) θ (N * F).source + θ ^ 3 := by
  have ⟨_, _, _, _⟩ := s.apart; have ⟨n, g, v, _⟩ := s.valid; have h := s.boundedDegreeHypotheses₂
  have ⟨_, _, _, _, _, _⟩ := h.errors
  have ⟨_, ex, f⟩ := h.fits s.frame'; have ⟨_, ex', f'⟩ := s.fits; have p := s.depth t1 wide; have j := f.jet_mem p.1; have w := (f.isJet θ).within
  have lu : N.source * Q.source ≤ (N * F).source := by rw [Amb.mul_source]; gcongr; exact s.le
  obtain ⟨t, ⟨t0, tl⟩, e, Z, a, b, sh, key⟩ := s.exists_rate le_rfl (by sites) ⟨le_sup_of_le_right j.1, sup_le l j.2⟩ (by sites [f.jet_lies θ]) p
  have z0 := sub_nonneg.2 (Amb.share_le_depth 𝒦.γ _ θ Z f'.valid a p.1)
  have r := f'.sq_le (by linarith) ⟨t1, (ex'.mem (mem_mul t1 wide v)).2⟩ a b z0 (by simp)
  grw [← ex'.tot.1] at r
  have c : (θ - (N * F).share 𝒦.γ θ X) ^ 2 ≤ (θ - (N * V * Q).share 𝒦.γ θ Z + 3 * 𝒦.slack) ^ 2 :=
    pow_le_pow_left₀ (sub_nonneg.2 (Amb.share_le_depth 𝒦.γ _ θ X f.valid l p.1)) (by
      linarith [sh 𝒦.γ (by simp), s.gauss_deficit z t1 wide, (f.jet_le (ex.mem (mem_mul t1 wide g))).1, Amb.share_sup_le 𝒦.γ _ θ _ _ f.valid l j.2]) 2
  simp only [Amb.tot, Amb.mul_deg, s.knife.deg, show V.deg false = 0 from s.knife.deg', s.source_eq] at r
  generalize θ - (N * V * Q).share 𝒦.γ θ Z = y at r c
  rw [← Amb.mul_source N F] at key
  rw [gauss, gauss, 𝒦.length_split l w, length, sup_comm, len_sup_eq _ _ _ (by within), add_div, ← length, ← length]
  have ⟨f0, f1⟩ := s.deg_mem; have ρ := h.slack_pos
  have : F.deg true * 𝒦.slack * 𝒦.slack ≤ 𝒦.H * 𝒦.slack * 1 := by have := h.one_le; gcongr; linarith
  linarith [mul_le_mul_of_nonneg_left r t0, mul_le_mul_of_nonneg_left c f0, mul_nonneg f0 (sq_nonneg (y - 9 * 𝒦.slack)), congrArg (· * y ^ 2) e,
    mul_nonneg t0 (mul_nonneg (add_nonneg (n.deg_nonneg true) (n.deg_nonneg false)) (sq_nonneg y)), h.slack_le 1,
    mul_le_mul_of_nonneg_right tl (pow_nonneg p.1 3), one_le_pow₀ (n := 3) t1]

theorem matching (l : X ≤ N.source) (x : Lies (S \ F.sites) X) :
    F.deg true * 𝒦.gauss N θ X ≤ (N.tot + θ) * 𝒦.gauss (N * F) θ (X * F.source) + 𝒦.η := by
  have ⟨d, _, _, _⟩ := s.apart; have ⟨n, g, v, q⟩ := s.valid; have h := s.boundedDegreeHypotheses₂
  have ⟨e0, _, _, _, _, _⟩ := h.errors
  have ⟨_, ex, f⟩ := h.fits s.frame'; have ⟨_, ex₀, f₀⟩ := h.fits s.frame; have p := s.depth t1 wide
  have ⟨c, ex', m⟩ := h.matched s.knife s.frame (by sites)
  have k := ex.mem (mem_mul t1 wide g); have k₀ := ex₀.mem (mem_min t1 wide)
  have ⟨lj, wj, _⟩ := f₀.isJet θ; have := f₀.jet_lies θ; have w := (f.isJet θ).within
  have ly := sup_le l lj
  have wy := wj.trans_le (le_sup_right (a := X))
  obtain ⟨t, ⟨t0, tl⟩, e, Z, a, b, sh, key⟩ := s.exists_rate ly (by sites) (f.jet_mem p.1) (by sites [f.jet_lies θ]) p
  have m := m.mul_const n v q (by sites) (by sites) (h.depth p) (ex'.mem (mem_min t1 wide)).2 (X := (X ⊔ 𝒦.jet N θ) * Q.source)
    (by rw [Amb.mul_source]; gcongr) (wy.mul (by within)) (by sites) (mul_right_comm N V Q ▸ a) (mul_right_comm N V Q ▸ b)
  have gen : (N * V * Q).gen = N.gen := by simp [q.gen, s.knife.gen]
  rw [q.colen_mul n (by sites) wy (by sites), mul_right_comm N Q V, s.knife.source, mul_one, Amb.colen, ← length, ← gen, ← length] at m
  have l₁ : X * F.source ≤ (N * F).source := by rw [Amb.mul_source]; gcongr
  have l₂ : 𝒦.jet N θ * F.source ≤ (N * F).source := by rw [Amb.mul_source]; gcongr
  have up : t * 𝒦.length (N * V * Q) ((X ⊔ 𝒦.jet N θ) * Q.source) Z ≤ 𝒦.gauss (N * F) θ (X * F.source) + 𝒦.slack := by
    have y := f.gauss_le k l₂
    rw [Amb.share_mul_source 𝒦.γ N F θ _ n g d lj] at y
    have : 𝒦.length (N * F) ((X ⊔ 𝒦.jet N θ) * F.source) (𝒦.jet (N * F) θ) ≤
        𝒦.gauss (N * F) θ (X * F.source) + 𝒦.gauss (N * F) θ (𝒦.jet N θ * F.source) := by
      rw [sup_mul_eq]; simp only [gauss, length, ← add_div]; exact div_le_div_of_nonneg_right (len_sup_le _ _ _ (by within)) f.scale_pos.le
    linarith [f.length_nonneg ((X ⊔ 𝒦.jet N θ) * Q.source) (𝒦.jet (N * F) θ), f.errors.2.2.2,
      mul_le_mul_of_nonneg_left (f₀.jet_le k₀).1 (f.prices k).2.1, mul_le_mul_of_nonneg_right (f.prices k).2.2 e0.le]
  have ρ := h.slack_pos.le; have ⟨θ0, _⟩ := p
  have lo : 𝒦.gauss N θ X - 𝒦.slack ≤ diagonal (c true) (c false) θ - 𝒦.length N N.source (X ⊔ 𝒦.jet N θ) := by
    have := le_of_abs_le (f₀.jet_le k₀).2; have ⟨_, _⟩ := h.cube_le 2
    rw [gauss, diagonal] at this ⊢
    linarith [𝒦.length_split l wj, mul_le_mul_of_nonneg_right ex₀.tot.2 (sq_nonneg θ), mul_le_mul_of_nonneg_right ex'.tot.1 (sq_nonneg θ),
      (by gcongr : θ ^ 2 * 𝒦.slack ^ 3 ≤ 𝒦.H ^ 2 * 𝒦.slack ^ 3)]
  have sz : (N * V * Q).share 𝒦.γ θ Z ≤ 3 * 𝒦.slack := by linarith [sh 𝒦.γ (by simp), s.gauss_deficit z t1 wide, (f.jet_le k).1]
  have z0 := Amb.share_nonneg 𝒦.γ _ θ Z s.fits.choose_spec.2.valid a
  have ⟨f0, f1⟩ := s.deg_mem; have n0 := n.tot_nonneg.trans ex'.tot.1; have o := h.one_le
  have n2 : c true + c false ≤ N.tot + θ := by linarith [ex'.tot.2, (h.cube_le 0).1, (h.cube_le 0).2]
  have n1 : c true + c false ≤ 2 * 𝒦.H := by linarith [N.tot_le_size.trans s.frame.size]
  have : (c true + c false) * (t * (c true + c false + A)) * θ * (N * V * Q).share 𝒦.γ θ Z ≤ 2 * 𝒦.H * (2 * 𝒦.H) * 𝒦.H * (3 * 𝒦.slack) := by
    have : 0 ≤ A := by linarith [h.sizes.1]
    gcongr ?_ * ?_ * ?_ * ?_; linarith [mul_le_mul_of_nonneg_right tl n0]
  have c₁ := mul_le_mul_of_nonneg_left lo f0; have c₂ := mul_le_mul_of_nonneg_right f1 ρ
  rw [e] at c₁ c₂ ⊢
  linarith [mul_le_mul_of_nonneg_left m t0, mul_le_mul_of_nonneg_left up n0, mul_le_mul_of_nonneg_right n1 ρ, h.slack_le 1, h.slack_le 3,
    mul_le_mul_of_nonneg_right tl e0.le, mul_le_mul_of_nonneg_right n2 (show 0 ≤ 𝒦.gauss (N * F) θ (X * F.source) from f.length_nonneg ..)]

end Scene
end Kit.Data
end RankTwoForms.Lift
