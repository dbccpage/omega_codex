import Gln.GaussianModel.SteinbergRankThree.Descent.RuledSurface.Ruling
import Gln.GaussianModel.SteinbergRankThree.Descent.RuledSurface.Comparison.FunctionField
import Gln.GaussianModel.SteinbergRankThree.Descent.RuledSurface.Comparison.ProductCover
import Gln.GaussianModel.RankTwo.BaseChange.ClassCalculus.HullComparison

noncomputable section
namespace SteinbergRankThree.Descent.Compare
open GaussianFoundations GaussianFoundations.Galois Maass Hodge Hodge.Variety Filter Topology
open RankTwoForms (Fun Surf)

theorem absorbed_of_fits {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] {𝓕 : Varieties Ω (Fin 2)} {D P κ a} (f : 𝓕.Fits D P κ)
    (d : 𝓕.Box D 1) (b : 𝓕.Box P a) (p : ∀ i, 0 < a i) (z : ∀ n, 0 < κ n) (full : 𝓕.hullIn P κ (∏ i, a i) = ∏ i, a i) : 𝓕.Absorbed P κ := by
  refine mul_one P ▸ Varieties.absorbed_of_mean b p z full .one fun Λ l ε e => ?_
  obtain ⟨m, m0, h⟩ := ((eventually_gt_atTop 0).and (f (min (ε / 2) Λ⁻¹) (by positivity))).exists
  have o := b.even.over.mul (d.even.over.pow m)
  replace h : 𝓕.hullIn (P * D ^ m) κ (m ^ 2 / Λ⁻¹) < (1 + ε) * m ^ 2 :=
    ((Varieties.hullIn_mono o z (by positivity) (by gcongr; simp)).trans h).trans_lt (by gcongr; simp [e])
  filter_upwards [Varieties.Stable.box_pow d m ε e, (Varieties.tendsto_hullIn o z (by positivity)).eventually_le_const h] with n ⟨V, v, e⟩ h
  refine ⟨V, _, fun _ => by simpa, v, ?_⟩
  rw [div_le_iff₀ (z n)] at h
  convert h using 1 <;> simp [e] <;> ring_nf

variable {G : HaarGroup} {A : Base G} {B C : A.Over} (R : B.Ruling) (f : B.Hom C) {T : Surf C.k} (c : R.surf.IsChange T f.emb) {ι : Type} [Finite ι]

def iso : Iso B.toBase R.surf := ⟨R.emb, R.emb_const, R.field_iff⟩

@[irreducible] def change : Iso C.toBase T := ((iso R).exists_change f c).choose

theorem change_fn {X : B.Ω.Sub ι} (x : B.v.field X) : (change R f c).emb (f.fn.emb X) = Fun.map f.emb (R.emb X) := by
  unfold change; exact ((iso R).exists_change f c).choose_spec x

theorem change_sys {X : Sys B.Ω} (x : X.Over B.V.const B.V.field) : (change R f c).sys (f.sys X) = c.toChange.sys ((iso R).sys X) := by
  refine ((change R f c).sys_sys (f.fn.const x.source) (f.fn.field x.kernel)).trans ?_
  rw [change_fn R f c (B.V.le x.source), change_fn R f c x.kernel, ← c.toChange_apply, ← c.toChange_apply]
  exact (Sys.map_sys c.toChange.toPPoint (((iso R).field (B.V.le x.source))) ((iso R).field x.kernel)).symm

theorem exists_width {X w} (x : C.V.Width X w) : ∃ Y, B.V.Finite Y ∧ f.sys Y = X := by
  obtain ⟨ι, _, L, α, l, -, rfl⟩ := x
  refine Finset.prod_induction _ (fun X => ∃ Y, B.V.Finite Y ∧ f.sys Y = X) ?_ ⟨1, .one, Sys.map_pow _ B.v.const_le .one 0⟩ fun i _ => ?_
  · rintro _ _ ⟨X, x, rfl⟩ ⟨Y, y, rfl⟩; exact ⟨_, x.mul y, Sys.map_mul _ B.v.const_le x.over y.over⟩
  obtain ⟨U, m, e⟩ := C.frames_eq.le (l.mem i)
  refine ⟨_, .of_width (B.v.width_pad' (B.ground.mem m) ⟨B.v.subset (B.ground.mem m), ?_, ?_⟩ (l.ne_zero i) (l.fixes i)), e ▸ Ultra.sys_pad f m (α i)⟩
  · rw [B.nhd_eq, ← C.nhd_eq]; exact (l.fits i).small
  · rw [B.bound_eq, ← C.bound_eq, B.ground.width_eq m, ← C.ground.width_eq m, e]; exact (l.fits i).wide

theorem exists_boxes_hullAt_eq {α : Type} [Encodable α] {a : Fin 2 → ℝ} {Z : α → ℕ → Sys (Fun B.k)} {Λ : α → ℝ} {Q : ℕ → Sys C.Ω × ℝ → Prop} (p : ∀ i, 0 < a i)
    (z : ∀ j, R.surf.V.family.Over (Z j)) (l : ∀ j, 0 ≤ Λ j) (q : ∀ n, ∀ᶠ P in late C.toBase, Q n P) :
    ∃ (P : ℕ → Sys B.Ω) (κ : ℕ → ℝ), (∀ n, B.V.Finite (P n) ∧ 0 < κ n ∧ Q n (f.sys (P n), κ n)) ∧
      Tendsto (fun n => B.V.cls (P n)) (hyperfilter ℕ) (𝓝 (∑ i, a i • R.N i)) ∧ R.surf.V.family.Box ((iso R).sys <| P ·) a ∧
        ∀ j, R.surf.V.family.hullIn (((iso R).sys <| P ·) * Z j) κ (Λ j) = R.surf.V.family.hullAt (Z j) a (Λ j) := by
  classical
  choose Y y using fun j n => (iso R).exists_sys (Z j n)
  have (n : ℕ) : ∃ P κ, (B.V.Finite P ∧ 0 < κ ∧ Q n (f.sys P, κ)) ∧ ‖B.V.cls P - ∑ i, a i • R.N i‖ ≤ (‖B.H‖ + 2) * (1 / (n + 1)) ∧
      (∃ W, Height.IsBox R.surf.V.height W a (1 / (n + 1)) (1 / (n + 1)) ∧ ∏ i, W i = (iso R).sys P) ∧ ∀ j, Encodable.encode j < n →
        (Y j n).Over B.V.const B.V.field → |(P * Y j n).hull B.V.const (Λ j * κ) / κ - R.surf.V.hull ((iso R).sys (Y j n)) a (Λ j)| ≤ 1 / (n + 1) := by
    have e := Nat.one_div_pos_of_nat (α := ℝ) (n := n)
    obtain ⟨X, η, ⟨w, le⟩, x, near, h⟩ := R.pad (((Finset.range n).preimage _ Encodable.encode_injective.injOn).image fun j => (Y j n, Λ j)) p e
    have late := eventually_iff_forall_finite_eventually_pads.1 (q n) _ (f.finite x) η w
    rw [← Ultra.map_pads f] at late
    obtain ⟨P, ⟨b, h⟩, late, ⟨o, k⟩, cls⟩ := (h.and_eventually <| (eventually_map.1 late).and <| (B.V.pad_width.choose_spec η w).and <|
      (B.v.tower.tendsto_pads w).norm.eventually_le_const (u := (‖B.H‖ + 1) * (1 / (n + 1))) (by grw [norm_smul_of_nonneg w.le, le]; linarith)).exists
    replace o := Polarised.Finite.of_width o
    refine ⟨_, 2 * P.2, ⟨o.mul x, by positivity, by rwa [Base.Over.Hom.sys, Sys.map_mul _ B.v.const_le o.over x.over]⟩, ?_, b,
      fun j m y => h (Y j n, Λ j) (Finset.mem_image_of_mem _ (by simpa)) y (l j)⟩
    rw [cls_mul o x, add_sub_assoc]; exact (norm_add_le_of_le cls near).trans_eq (by ring)
  choose P κ q near b h using this
  have zero := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mono_left Nat.hyperfilter_le_atTop
  have box : R.surf.V.family.Box ((iso R).sys <| P ·) a := fun ε e => (zero.eventually_le_const e).mono fun n l => (b n).imp fun W => .imp_left fun b =>
    show Height.IsBox R.surf.V.height W (a · * 1) (ε * 1) ε by simp only [mul_one]; exact ⟨b.over, fun i => (b.same i).mono l l, fun n => (b.other n).mono l l⟩
  refine ⟨P, κ, q, tendsto_sub_nhds_zero_iff.1 (squeeze_zero_norm near (by simpa using zero.const_mul (‖B.H‖ + 2))), box, fun j => Varieties.lim_eq _ ?_⟩
  refine (RankTwoForms.Slopes.tendsto_hullAt _ (z j) p (l j)).congr_dist (squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ zero)
  filter_upwards [z j, Nat.hyperfilter_le_atTop (eventually_gt_atTop (Encodable.encode j))] with n z m
  obtain ⟨y, e⟩ := y j n z
  have := h n j m y
  rwa [← (iso R).hull ((q n).1.over.mul y), (iso R).sys_mul (q n).1.over y, e, abs_sub_comm] at this

theorem exists_pads {a : Fin 2 → ℝ} {X : Sys C.Ω} {Q : ℕ → Sys C.Ω × ℝ → Prop} (p : ∀ i, 0 < a i) (x : X.Over C.V.const C.V.field)
    (q : ∀ n, ∀ᶠ P in late C.toBase, Q n P) :
    ∃ P : ℕ → _, (∀ n, Q n (P n)) ∧ Tendsto (fun n => C.V.cls (P n).1) (hyperfilter ℕ) (𝓝 (∑ i, a i • f.cl (R.N i))) ∧
      Tendsto (fun n => (P n).1.hull C.V.const (a 0 * a 1 * (P n).2) / (P n).2) (hyperfilter ℕ) (𝓝 (a 0 * a 1)) ∧ ∀ Λ ≥ 0,
        Tendsto (fun n => ((P n).1 * X).hull C.V.const (Λ * (P n).2) / (P n).2) (hyperfilter ℕ) (𝓝 (T.V.hull ((change R f c).sys X) a Λ)) := by
  set σ := change R f c
  let e := c.toChange.family
  have (i : ℕ) : ∃ Y, B.V.Finite Y ∧ Sys.Covers C.V.const ((1 / (i + 1)) ^ 2) (f.sys Y) X := by
    obtain ⟨_, -, _, w, h⟩ := isTame C.toBase X x ((1 / (i + 1)) ^ 2) (by positivity)
    obtain ⟨Y, y, rfl⟩ := exists_width f w
    exact ⟨Y, y, h⟩
  choose Y y cov using this
  obtain ⟨D, d⟩ := R.surf.V.family.exists_box (a := 1) fun _ => zero_le_one
  have oy (i m : ℕ) : R.surf.V.family.Over ((fun _ => (iso R).sys (Y i)) * D ^ m) := .mul (.of_forall fun _ => (iso R).over (y i).over) (d.even.over.pow m)
  have a0 : 0 ≤ ∏ i, a i := Finset.prod_nonneg fun i _ => (p i).le
  obtain ⟨P, κ, q, t, b, h⟩ := exists_boxes_hullAt_eq R f (α := Option (ℕ × ℕ)) (Z := (·.elim 1 fun j => (fun _ => (iso R).sys (Y j.1)) * D ^ j.2))
    (Λ := (·.elim (∏ i, a i) fun j => j.2 ^ 2 / (1 / (j.1 + 1)))) p (·.rec .one fun _ => oy ..) (·.rec a0 fun _ => by dsimp; positivity) q
  have z (n) := (q n).2.1
  have o (n) := (f.finite (q n).1).over
  have op := (e.box b).even.over
  have ox : T.V.family.Over fun _ => σ.sys X := .of_forall fun _ => σ.over x
  have eq (n) : e.sys ((iso R).sys <| P ·) n = σ.sys (f.sys (P n)) := (change_sys R f c (q n).1.over).symm
  have full : T.V.family.hullIn (e.sys ((iso R).sys <| P ·)) κ (∏ i, a i) = ∏ i, a i := by
    simpa only [e.hullIn b.even.over z a0, Option.elim, mul_one, Varieties.hullAt_one p a0, min_self] using h none
  have fits : T.V.family.Fits (e.sys D) (e.sys ((iso R).sys <| P ·) * fun _ => σ.sys X) κ := fun ε e0 => by
    obtain ⟨i, l⟩ := exists_nat_one_div_lt (half_pos e0)
    obtain ⟨_, _, t, -, k⟩ := Varieties.exists_fits (fun _ : Unit => R.surf.V.modest ((iso R).over (y i).over)) d p
    filter_upwards [(k ()).hullAt_le t d (.of_forall fun _ => (iso R).over (y i).over) (Nat.one_div_pos_of_nat (n := i))] with m k
    replace k := (h (some (i, m))).trans_le k
    have l0 : (0 : ℝ) ≤ m ^ 2 / ε := by positivity
    refine (Varieties.hullIn_mono (Λ' := m ^ 2 / (1 / (i + 1))) ((op.mul ox).mul ((e.over d.even.over).pow m)) z l0 (by gcongr; linarith)).trans <|
      (le_of_tendsto_of_tendsto (Varieties.tendsto_hullIn ((op.mul ox).mul ((e.over d.even.over).pow m)) z (by positivity))
        ((Varieties.tendsto_hullIn (Λ := m ^ 2 / (1 / (i + 1))) (b.even.over.mul (oy i m)) z (by positivity)).add_const (1 / (i + 1) * m ^ 2 : ℝ)) ?_).trans <|
        (add_le_add k le_rfl).trans (by rw [← add_mul]; gcongr ?_ * _; linarith)
    filter_upwards [d.even.over] with n d
    obtain ⟨E, k⟩ := (iso R).exists_sys (D n)
    obtain ⟨oe, k⟩ := k d
    have fe : (f.sys E).Over C.V.const C.V.field := f.fn.towerHom.over oe
    have := z n
    have (X : Sys C.Ω) (x : X.Over C.V.const C.V.field) (Λ) : (e.sys ((iso R).sys <| P ·) n * σ.sys X * c.toChange.sys (D n) ^ m).hull T.V.const Λ =
        (X * (f.sys (P n) * f.sys E ^ m)).hull C.V.const Λ := by
      rw [← σ.hull (x.mul ((o n).mul (fe.pow m))), σ.sys_mul x ((o n).mul (fe.pow m)), σ.sys_mul (o n) (fe.pow m), σ.sys_pow fe, eq, ← k,
        ← change_sys R f c oe, mul_comm _ (σ.sys X), mul_assoc]
    have old := this _ (f.finite (y i)).over (m ^ 2 / (1 / (i + 1)) * κ n)
    have o₁ := (iso R).over (q n).1.over; have o₂ := (iso R).over (y i).over
    rw [change_sys R f c (y i).over, RankTwoForms.Changes.sys, ← Sys.map_pow _ R.surf.V.le d, mul_assoc, ← Sys.map_mul _ R.surf.V.le o₂ (d.pow m)] at old
    erw [← Sys.map_mul _ R.surf.V.le o₁ (o₂.mul (d.pow m)), c.toChange.hull_sys (o₁.mul (o₂.mul (d.pow m))) (by positivity)] at old
    refine (div_le_div_of_nonneg_right ((this X x _).trans_le (cov i _ ((o n).mul (fe.pow m)).top _ (by positivity))) (z n).le).trans_eq ?_
    rw [add_div]; exact congr($old.symm / κ n + $(by field))
  have pad : T.V.family.IsPad _ κ a := ⟨p, z, e.box b, full, absorbed_of_fits (fits.of_mul (e.over d.even.over) op ox z) (e.box d) (e.box b) p z full⟩
  refine ⟨fun n => (f.sys (P n), κ n), (q · |>.2.2), ?_, ?_, fun Λ l => ?_⟩
  · simpa only [map_sum, map_smul] using ((f.cl.continuous.tendsto _).comp t).congr fun n => f.cl_cls (q n).1
  · rw [← Fin.prod_univ_two]; nth_rw 2 [← full]
    exact (Varieties.tendsto_hullIn op z a0).congr fun n => by rw [eq]; exact congr($(σ.hull (o n) _) / _)
  rw [← T.V.hullAt_family, ← pad.hullIn_eq_hullAt (e.box d) fits (T.V.modest (σ.over x)) l]
  exact (Varieties.tendsto_hullIn (op.mul ox) z l).congr fun n => by
    rw [Pi.mul_apply, eq, ← σ.sys_mul (o n) x]; exact congr($(σ.hull ((o n).mul x) _) / _)

def _root_.SteinbergRankThree.Descent.Base.Ruling.link : Link C.toBase T where
  toIso := change R f c
  N i := f.cl (R.N i)
  N_dot i j := by fin_cases i <;> fin_cases j <;> simp [(R.isNull _).null, R.N_dot, dot_comm (R.N 1) (R.N 0)]
  Old X := ∃ Y, B.V.Finite Y ∧ f.sys Y = X
  finite := fun ⟨_, y, e⟩ => e ▸ f.finite y
  degree := by
    rintro _ ⟨X, x, rfl⟩ i
    obtain ⟨N, K, rfl⟩ := X.exists_rep
    obtain ⟨n, k, p⟩ := Sys.over_sys.1 x.over
    have inf := R.emb.map_inf (B.v.const_le n) k
    have exc := R.emb.exc_apply_apply (B.v.const_le n) k
    have y : R.surf.Fixed (sys (R.emb N) (R.emb K)) := Surf.fixed_sys.2
      ⟨(iso R).const n, (iso R).field k, exc ▸ p, inf ▸ ⟨(iso R).field (Class.inf _ (B.V.le n) k), fun i => R.bdl i x⟩⟩
    rw [change_sys R f c x.over, (iso R).sys_sys n k, c.toChange_sys]
    erw [← c.cl_cls y]
    rw [c.cl_fst, y.cls_fst_sys, ← inf, R.ht i x, exc, ← f.cl_cls x]
    simp [chern, p.ne']
  width := exists_width f
  dense i := by
    have z := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    choose X _ _ x h _ using fun n : ℕ => R.pad (a := fun j => (if j = i then 1 else 0) + 1 / (n + 1)) ∅ (fun _ => by positivity) (Nat.one_div_pos_of_nat (n := n))
    have t := (squeeze_zero_norm h z).add (tendsto_finsetSum .univ fun j _ => (z.const_add (if j = i then 1 else 0)).smul_const (R.N j))
    exact ⟨(f.sys <| X ·), fun n => ⟨_, x n, rfl⟩,
      ((f.cl.continuous.tendsto _).comp (f := (B.V.cls <| X ·)) (by simpa using t)).congr fun n => f.cl_cls (x n)⟩
  pad := exists_pads R f c

end SteinbergRankThree.Descent.Compare
