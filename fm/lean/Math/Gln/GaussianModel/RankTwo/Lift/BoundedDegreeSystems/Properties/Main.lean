import Gln.GaussianModel.RankTwo.Lift.BoundedDegreeSystems.Properties.GeneralSection

noncomputable section
namespace RankTwoForms.Lift
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField
open Set hiding diagonal

namespace Kit.Data.BoundedDegreeHypotheses
variable {K : Lin} [Tensor K] [ValuedField K] {P : Type} {𝒦 : Kit.Data K P} {N : Amb K P} {A M ε θ : ℝ} (h : 𝒦.BoundedDegreeHypotheses A M ε)
include h

theorem top : 𝒦.H ∈ Icc 0 M := h.depth ⟨zero_le_one.trans h.one_le, le_rfl⟩

theorem le_η {x y : ℝ} {c : ℝ} (l : x ≤ y + c * (M ^ 3 * ε)) (k : c ≤ 99 := by norm_num) : x ≤ y + 𝒦.η := by
  have ⟨_, _, _, _, _, _⟩ := h.errors
  linarith [mul_le_mul_of_nonneg_right k (by linarith : 0 ≤ M ^ 3 * ε)]

theorem atPoints : 𝒦.AtPoints :=
  have ⟨_, _, _, _, _, _⟩ := h.errors
  { rel_on n := let ⟨_, _, f⟩ := h.fits n; f.rel_on
    share_rel n := let ⟨_, _, f⟩ := h.fits n; (f.share_rel h.top).1.trans (by linarith)
    balanced {N θ X} n p l := by
      have ⟨_, x, f⟩ := h.fits n
      linarith [f.balanced (h.depth p) l, h.mul_vol_le x n ⟨N.share_nonneg 𝒦.w θ X f.valid l, (N.share_le_depth 𝒦.w θ X f.valid l p.1).trans p.2⟩]
    le_dim n p := let ⟨_, x, f⟩ := h.fits n; (mul_le_mul_of_nonneg_left (x.vol f.valid) p.1).trans (h.le_η (f.le_dim (h.depth p)))
    cut {N F i θ X S} n f g z d m p l c := by
      obtain ⟨_, T, V, Q, _, x, s⟩ := h.exists_scene i n f g.le d m X c
      have ⟨_, _, _, _⟩ := s.apart
      exact ⟨_, s.le, by sites [s.valid.2.2.2], s.rank, by linarith [s.deficit p.2, F.deficit_eq 𝒦.w θ Q.source, (h.cube_le 1).1, (h.cube_le 1).2],
        s.cut z p l x⟩ }

theorem separator {D : Amb K P} {S : Set Site} {E : Bool → K.Mod Unit} (b : Amb.Prod 𝒦.Basic D) (d : Disjoint S D.sites) (g : D.gen = 0) (n : D.count ≤ 9)
    (deg : ∀ i, D.deg i = θ) (c : S.Countable) (l : ∀ i, E i ≤ D.source) (w : D.source ≲ E true ⊔ E false) (o : ∀ i, Lies Sᶜ (E i))
    (s : ∀ i, D.share (𝒦.page i) θ (E i) ≤ 𝒦.η) (x : D.share 𝒦.γ θ (E true ⊔ E false) ≤ 𝒦.η) (y : 𝒦.H + ε ≤ D.share 𝒦.w 𝒦.H (E true ⊔ E false) + 𝒦.η) :
    ∃ (D : _) (E : Bool → K.Mod Unit), 𝒦.Plain D ∧ Disjoint S D.sites ∧ D.gen = 0 ∧ D.count ≤ 9 ∧
      (∀ i, D.deg i = θ ∧ E i ≤ D.source ∧ Lies D.sites (E i) ∧ D.share (𝒦.page !i) θ (E i) ≤ 𝒦.η) ∧
      D.share 𝒦.γ θ (E true ⊔ E false) ≤ 𝒦.η ∧ 𝒦.H ≤ D.share 𝒦.w 𝒦.H (E true ⊔ E false) + 𝒦.η ∧
      ∃ δ ≤ E true ⊔ E false, Lies D.sites δ ∧ rk (span δ) = D.rank ∧ 𝒦.H ≤ D.share 𝒦.w 𝒦.H δ + 𝒦.η := by
  have v := b.valid_of fun _ => h.valid
  have e := h.ε_pos; have := o true; have := o false
  obtain ⟨δ, le, _, r, z⟩ := v.exists_section (h.old b) (sup_le (l true) (l false)) w (by sites) c h.top.1 e
  obtain ⟨T, _, cT, _⟩ := Lies.exists_countable (by sites : Lies Sᶜ (δ.prod ((E true).prod (E false))))
  have src : (D * .const (T \ D.sites) 1).source = D.source := mul_one _
  have rank : (D * .const (T \ D.sites) 1).rank = D.rank := by simp
  have sh : (D * .const (T \ D.sites) 1).share = D.share := by ext; rw [Amb.share, Amb.share, src, rank]; simp [vanish_def]
  refine ⟨D * .const (T \ D.sites) 1, fun i => E !i, (b.mono fun _ => .inl).mul (plain_of_isConst
    (Amb.isConst_const (cT.mono sdiff_subset) (by simp) le_rfl (by simp))) disjoint_sdiff_right, by sites, by simpa, by simpa, ?_⟩
  simp only [src, rank, sh, Bool.not_true, Bool.not_false, sup_comm (E false)]
  exact ⟨fun i => ⟨by simp [deg], l _, by cases !i <;> sites, s _⟩, x, by linarith, δ, le, by sites, r, by linarith⟩

theorem atGauss : 𝒦.AtGauss :=
  have ⟨e, _, _, _, _, _⟩ := h.errors
  have ⟨_, _⟩ := h.cube_le 0
  { share_rel' n := let ⟨_, _, f⟩ := h.fits n; (f.share_rel h.top).2.trans (by linarith)
    jet_lies n _ := let ⟨_, _, f⟩ := h.fits n; f.jet_lies _
    jet_mem n t := let ⟨_, _, f⟩ := h.fits n; f.jet_mem (by linarith)
    share_jet n t b := let ⟨_, x, f⟩ := h.fits n; (f.jet_le (x.mem (mem_min t b))).1.trans (by linarith)
    gauss_le {N θ X} n t b l := by
      have ⟨_, x, f⟩ := h.fits n
      have := N.share_nonneg 𝒦.γ θ X f.valid l
      refine (h.le_η (f.gauss_le (x.mem (mem_min t b)) l)).trans ?_
      rw [mul_right_comm 2]; gcongr ?_ * _ * _ + _; linarith [x.tot.2, b true, f.valid.deg_le_tot true]
    gauss_source {N θ} n t b := by
      have ⟨_, k, f⟩ := h.fits n
      have ⟨x, y⟩ := abs_le.1 (f.jet_le (k.mem (mem_min t b))).2
      rw [diagonal] at x y; rw [abs_le]
      constructor <;> linarith [one_le_pow₀ (n := 3) t, mul_le_mul_of_nonneg_right k.tot.1 (sq_nonneg θ),
        mul_le_mul_of_nonneg_right (k.tot.2.trans (by linarith : _ ≤ N.tot + θ)) (sq_nonneg θ)]
    matching {N F θ X} n f g z d m t b l o := by
      obtain ⟨_, T, V, Q, -, x, s⟩ := h.exists_scene true n f (by omega) d m X countable_empty
      exact s.matching z t b l (Lies.inter x o)
    cut' {N F θ X S} n f g z d m t b l c := by
      obtain ⟨_, T, V, Q, _, x, s⟩ := h.exists_scene true n f (by omega) d m X c
      have ⟨_, _, _, _⟩ := s.apart
      exact ⟨_, s.le, by sites [s.valid.2.2.2], s.rank, by linarith [s.gauss_deficit z t b, F.deficit_eq 𝒦.γ θ Q.source], s.cut' z t b l x⟩
    maximum {N i θ t X} n p q l := by
      refine (Amb.share_mono _ q.2 le_rfl (h.plain_valid n.plain) l).trans ?_
      obtain ⟨N, Q, m, q, d, rfl⟩ := n.exists_pure
      obtain ⟨Y, y⟩ := q.exists_stands (m.prod.valid_of fun _ => h.valid) d l
      simpa only [y.share] using h.share_le m p y.le
    jet_generates {N θ X} n t b l := by
      have ⟨a, x, f⟩ := h.fits n
      have o (i) : 1 ≤ a i - θ := by linarith [b i, (x i).1]
      have o := one_le_mul_of_one_le_of_one_le (o true) (o false)
      linarith [h.le_η (f.jet_generates (x.mem (mem_min t b)) h.top l), le_mul_of_one_le_left (f.length_nonneg (𝒦.jet N θ) (X ⊔ 𝒦.zero N 𝒦.H)) h.one_le,
        le_mul_of_one_le_left (sub_nonneg.2 (N.share_le_depth 𝒦.w _ X f.valid l h.top.1)) o]
    glue {N θ} n t b := let ⟨_, x, f⟩ := h.fits n; (f.glue (x.mem <| mem_min (θ := 2 * θ) (by linarith) fun i => by linarith [b i]) (m := θ) ⟨by linarith, by linarith⟩ _).imp
      fun _ k => ⟨fun i => ⟨(k.1 i).1, (k.1 i).2.trans (by linarith)⟩, k.2.trans (by linarith)⟩
    exists_separator {θ S} p c := by
      have t : 0 < θ := (inv_pos.2 (one_pos.trans_le h.one_le)).trans_le p.1
      obtain ⟨D, W, a, v, v', dw, b, d, g, n, deg, k⟩ := h.exists_square ⟨t, p.2⟩ c
      choose deg a0 a1 using deg
      have m (i) : a i ∈ Icc 0 M := ⟨by linarith [a0 i], by linarith [a1 i, p.2, h.sizes.1, h.le_M, h.one_le]⟩
      have pos := mul_pos (sub_pos.2 (a0 true)) (sub_pos.2 (a0 false))
      have f : 𝒦.Fits D (a true) (a false) M _ :=
        ⟨h.toCanonical, (Nat.max_eq_zero_iff.1 g).1.symm ▸ k, v, one_pos.trans_le (h.one_le_unit _), h.sizes.2.1, m _, m _, by positivity⟩
      have q : θ ∈ Icc 0 (min (a true) (a false)) := ⟨t.le, le_min (a0 _).le (a0 _).le⟩
      have small : (a true - θ) * (a false - θ) * ε ≤ ε := mul_le_of_le_one_left e.le (by nlinarith only [a0 true, a0 false, a1 true, a1 false])
      obtain ⟨I, i, x, y⟩ := f.exists_glue q ⟨t.le, le_rfl⟩ (c.union v'.countable) (by sites)
      choose l w o s using i
      have l₂ := sup_le (l true) (l false); have w₂ := (w true).trans_le (le_sup_left (b := I false))
      have gen : 𝒦.H - D.share 𝒦.w 𝒦.H (I true ⊔ I false) ≤ 20 * (M ^ 3 * ε) := le_of_mul_le_mul_left (by
        linarith [f.lower (s := D.share 𝒦.w 𝒦.H (I true ⊔ I false)) (t := 0) 2 q h.top l₂ w₂ (by linarith [f.nonneg, f.errors.2.1])
          (by linarith [f.errors.2.1])]) pos
      have := o true; have := o false
      have sum : (I true ⊔ I false) * W.source = I true * W.source ⊔ I false * W.source := sup_mul_eq
      rw [← Amb.share_mul_source _ D W _ _ v v' dw l₂, sum] at x gen
      have w₃ : (D * W).source ≲ I true * W.source ⊔ I false * W.source := sum ▸ w₂.mul (by within)
      have l₃ (i) : I i * W.source ≤ (D * W).source := by have := o i; rw [Amb.mul_source]; gcongr; exact l i
      have s₃ (i) := (Amb.share_mul_source (𝒦.page i) D W θ _ v v' dw (l i) (by sites [o i])).trans_le (s i)
      have o₃ (i) : Lies Sᶜ (I i * W.source) := by sites [o i]
      exact h.separator b (E := fun i => I i * W.source) d g n deg c l₃ w₃ o₃ (fun i => by linarith [s₃ i]) (by linarith) (by linarith) }

abbrev toBoundedDegreeSystems : Kit K P := { toData := 𝒦, toStock := h.toStock, toAtPoints := h.atPoints, toAtGauss := h.atGauss }

end Kit.Data.BoundedDegreeHypotheses
end RankTwoForms.Lift
