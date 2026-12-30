import Gln.GaussianModel.Ramanujan.HodgeSign.PrimitiveEigenvector
import Gln.GaussianModel.Ramanujan.Cycles.BlowUp.ExcessIntersection
import Gln.GaussianModel.Ramanujan.Cycles.BlowUp.Rees.Main

namespace RamanujanBound.Sign

open Function Variety Covering Test

variable {k : Type} [Field k] {X W : Variety k} {σ ι J : Type} [Fintype σ] [Fintype ι] [Fintype J]

theorem mem_cone_of_mul {π : Map W X} {f : W.Form} (reg : IsRegular f.val) {s : X.Form} {b : W.A} {w : W.Point} (e : π.ring s.val = f.val * b)
    (n : b ∉ w.ideal) : π.deg s.deg - f.deg ∈ w.cone :=
  ⟨b, W.O.mem_iff_proj.2 (reg.left ((W.O.proj_smul f.mem _ b).symm.trans (W.O.proj_of_mem (by rw [smul_eq_mul, ← e]; exact π.map_mem s.mem)))), n⟩

namespace Cylinder

variable (Q : Cylinder X σ) {x : X.Point} {u : k} {π : Map W Q.V} {f : W.Form}

theorem shift_pt (u : k) (y : Q.V.Point) : (Q.shift u).pt ((Q.shift (-u)).pt y) = y := by
  rw [← Map.pt_comp, Q.shift_comp (add_neg_cancel u), Map.pt_id]

theorem mem_of_le {y : Q.V.Point} (l : (Q.shift (-u)).pt (Q.slice.pt x) ≤ y) (s : σ) : Q.T.val s ∈ ((Q.shift u).pt y).ideal :=
  (Q.shift u).pt_mono l (by simp [Q.shift_pt, Q.slice.mem_pt (Q.T.mem _)])

theorem exceptional_shift {z : Q.V.Point} (h : π.Exceptional ((Q.shift (-u)).pt z) f) : ((Q.shift u).comp π).Exceptional z f := by
  have e (u : k) a : (Q.shift (-u)).ring ((Q.shift u).ring a) = a := congr($(Q.shift_comp (add_neg_cancel u)).ring a)
  refine ⟨h.regular, fun a m => h.dvd _ (by rwa [Map.Onto.mem_pt, e]), fun w => ?_⟩
  obtain ⟨a, m, h⟩ := h.free w
  exact ⟨_, (Map.Onto.mem_pt _).1 m, by rwa [Map.comp_ring, RingHom.comp_apply, show (Q.shift u).ring _ = a by simpa using e (-u) a]⟩

theorem generated_rest [X.Projective] [Nonempty σ] {x : J → X.Point} {u : J → k} (inj : Injective u) {f : J → W.Form} {h : X.G} (free : X.Generated h)
    (ex : ∀ j, ((Q.shift (u j)).comp π).Exceptional (Q.slice.pt (x j)) (f j))
    (cut : ∀ j, ∃ (n : ℕ) (s : Fin n → X.Form), Ideal.span (.range fun i => (s i).val) = (x j).ideal ∧ ∀ i, X.Generated (-(s i).deg + h)) :
    W.Generated (π.deg (Q.π.deg h + Fintype.card J • Q.T.deg) - ∑ j, (f j).deg) := fun w => by
  classical
  have key (j) (bad : π.deg Q.T.deg - (f j).deg ∉ w.cone) :
      (∀ s : σ, Q.T.val s ∈ ((Q.shift (u j)).pt (π.pt w)).ideal) ∧ π.deg (Q.π.deg h) - (f j).deg ∈ w.cone := by
    let I := (Ideal.span {(f j).val} * w.ideal).comap ((Q.shift (u j)).comp π).ring
    have mem (s : Q.V.Form) (m : s.val ∈ (Q.slice.pt (x j)).ideal) (n : π.deg s.deg - (f j).deg ∉ w.cone) : s.val ∈ I :=
      have ⟨b, e⟩ := (ex j).dvd _ m
      Ideal.mem_span_singleton_mul.2 ⟨b, by_contra fun h => n (by simpa using mem_cone_of_mul (ex j).regular e h), e.symm⟩
    have var (s : σ) : Q.T.val s ∈ I := mem (Q.T.form s) (by simp [Q.slice.mem_pt (Q.T.mem _)]) bad
    refine ⟨fun s => by rw [← Map.pt_comp, Map.mem_pt _ (Q.T.mem _)]; exact (Ideal.mul_le_inf (var s)).2, by_contra fun n => ?_⟩
    obtain ⟨r, s, span, gen⟩ := cut j
    have le : (Q.slice.pt (x j)).ideal ≤ I := by
      rw [← (Q.level_dim _).1, level_ideal]
      refine sup_le (Ideal.map_le_iff_le_comap.2 (span.ge.trans (Ideal.span_le.2 (Set.range_subset_iff.2 fun i => ?_))))
        (Ideal.span_le.2 (Set.image_subset_iff.2 fun s _ => var s))
      refine mem (Q.π.form (s i)) ((Q.mem_pt _ _).1 (by rw [pt_slice]; exact span.le (Ideal.subset_span ⟨i, rfl⟩))) fun m => n ?_
      convert add_mem m ((gen i).comap (Q.π.comp π) w) using 1; simp; abel
    obtain ⟨a, m, b, n, e⟩ := (ex j).free w
    obtain ⟨c, m, e'⟩ := Ideal.mem_span_singleton_mul.1 (le m)
    exact n ((ex j).regular.left (e'.trans e) ▸ m)
  by_cases c : ∀ j, π.deg Q.T.deg - (f j).deg ∈ w.cone
  · convert add_mem (free.comap (Q.π.comp π) w) (sum_mem (t := .univ) fun j _ => c j) using 1; simp; abel
  obtain ⟨j, bad⟩ := not_forall.1 c
  convert add_mem (add_mem (key j bad).2 (Q.generated.comap π w)) (sum_mem (t := Finset.univ.erase j) fun i m =>
    by_contra fun n => Finset.ne_of_mem_erase m (inj (Q.shift_eq (key i n).1 (key j bad).1))) using 1
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ j)]; simp; abel

end Cylinder

variable [IsGround k] {p : ℕ} [CharP k p] [Fact p.Prime] [X.Projective] [X.Integral] {Γ M : Type} [Group Γ] [AddCommGroup M] [Module ℂ M]
  {ρ : Representation ℂ Γ M} {C : X.Covering Γ} [hC : C.Smooth] {z : J → X.Point} (B : BlowUp z)

instance : (C.comap B.map).Smooth := ⟨B.smoothAlong hC.out⟩

theorem probe_pull_blowUp {x : X.Point} (hx : x ∈ C.Z) (smooth : (X.cut x.ideal).SmoothAlong ⊥) (dim : 2 * x.dim ≤ X.dim) (T : C.Hom C) [T.Onto]
    (miss : ∀ j y, x ≤ y → ¬ z j ≤ T.pt y) {A : X.G} (ample : X.Ample A) {ξ : C.Test ρ} {g : M}
    (value : (C.hom (X.cutMap x.ideal)).pull (T.pull ξ) = Covering.point _ ρ (generic _) g) :
    Probe (.empty _) (B.map.deg A) ((C.hom B.map).pull ξ) g := by
  obtain ⟨ι, lin, e, one⟩ := B.lift (T.toMap.comp (X.cutMap x.ideal)) 1 fun j => .one fun y => by
    rw [Map.pt_comp]; exact miss j _ ((X.range_pt_cut _).le ⟨y, rfl⟩)
  refine ⟨X.cut x.ideal, inferInstance, inferInstance, inferInstance, C.comap (X.cutMap x.ideal), smooth_of_all smooth,
    homOver (C.hom B.map) (T.comp (C.hom (X.cutMap x.ideal))) ι e, lin,
    Map.Immersion.of_comp (f := B.map) (g := ι) (e ▸ Map.Onto.immersion _), mem_cut hx, nofun, by simpa [B.dim], fun y g => ?_, ?_⟩
  · obtain ⟨n, h⟩ := (B.ample ample).exists
    obtain ⟨m, h⟩ := (h (ι.pt y) g).exists
    have (j : J) : (B.form j).deg ∈ (ι.pt y).cone := ⟨_, (B.form j).mem, by rw [ι.mem_pt (B.form j).mem, ← ι.form_val, one]; exact Ideal.one_notMem _⟩
    refine ⟨m * n, show _ ∈ (ι.pt y).cone from ?_⟩
    convert add_mem h (nsmul_mem (sum_mem (t := .univ) fun j _ => this j) m) using 1
    rw [map_nsmul]; module
  · rw [← value, ← Hom.pull_comp, ← Hom.pull_comp]; congr 2; exact hom_ext e

theorem pull_cyc_eq_zero [W.Projective] [W.Integral] {D : W.Covering Γ} [D.Smooth] (f : D.Hom C) {x : X.Point} (hx : x ∈ C.Z) (h : ∀ w, ¬ x ≤ f.pt w) (m : M) :
    f.pull (C.cyc ρ x m) = 0 := by
  refine pull_cyc_of_gen f (zero_mem _) ?_
  rw [gen_eq_of hx, f.pull_of_eq_zero (x.over.on_dom (mem_dom_spread hx m)) fun w m => h w (x.over.on.supp m)]; simp

theorem exists_carries (disjoint : ∀ i j y, z i ≤ y → z j ≤ y → i = j) {x : J → X.Point} (hx : ∀ j, x j ∈ C.Z)
    (smooth : ∀ j, (X.cut (x j).ideal).SmoothAlong ⊥) (T : J → C.Hom C) [∀ j, (T j).Linear]
    (ex : ∀ j, ((T j).toMap.comp B.map).Exceptional (x j) (B.form j)) {A h : X.G} {ξ w : C.Test ρ} {g : J → M}
    (sum : ξ = ∑ j, (T j).pull (C.cyc ρ (x j) (g j)) - chern A w) (j : J) (fixed : (T j).pull ξ = ξ)
    {ν : ℚ} (excess : (x j).Excess h ν) (s : X.Form) (n : ℤ)
    (deg : (T j).deg h = A + n • s.deg) (unit : ∀ y, z j ≤ y → s.val ∉ y.ideal) {μ l : ℂ} (hl : l * (μ - (-1) ^ (x j).dim) = μ)
    (value : (C.hom (X.cutMap (x j).ideal)).pull ξ = Covering.point _ ρ (generic _) ((μ * ν) • g j)) :
    ∃ θ r, Carries (.empty _) (B.map.deg A) ((C.hom B.map).pull ξ) (B.form j) θ ∧ chern (B.map.deg A - ∑ i, (B.form i).deg) r + θ =
      l • ((C.hom B.map).pull ((T j).pull (C.cyc ρ (x j) (g j))) - chern (B.form j).deg ((C.hom B.map).pull w)) := by
  obtain ⟨F, _, _, E, _, i, _, ker⟩ : ∃ (F : Variety k) (_ : F.Projective) (_ : F.Integral) (E : F.Covering Γ) (_ : E.Smooth)
      (i : E.Hom (C.comap B.map)) (_ : i.Onto), RingHom.ker i.ring = .span {(B.form j).val} :=
    ⟨_, inferInstance, B.integral j, _, smooth_of_all (B.smooth_cut j), (C.comap B.map).hom (B.W.cutMap _), inferInstanceAs (B.W.cutMap _).Onto, Ideal.mk_ker⟩
  have div := isDivisor_of_ker ker (ex j).regular.ne_zero
  have zero : i.ring (B.form j).val = 0 := ker.ge (Ideal.mem_span_singleton_self _)
  have inside y : z j ≤ B.map.pt (i.pt y) := (B.exceptional j).le_pt.2 (by simp [i.mem_pt (B.form j).mem, zero])
  have off {j'} (n : j' ≠ j) y : (B.form j').val ∉ (i.pt y).ideal := fun m => n (disjoint _ _ _ ((B.exceptional j').le_pt.2 m) (inside y))
  obtain ⟨q, -, hq, -⟩ := exists_factor (C.hom (X.cutMap (x j).ideal)) (((T j).comp (C.hom B.map)).comp i) fun a m =>
    ker.ge (Ideal.mem_span_singleton.2 ((ex j).dvd a (Ideal.mk_ker.le m)))
  obtain ⟨δ, r, e₁, e₂⟩ := excess ρ ((T j).comp (C.hom B.map)) i q (hx j) (ex j) div zero (congrArg Hom.toMap hq) (g j)
  have c₁ : (chern (i.deg (((T j).comp (C.hom B.map)).deg h)) : Module.End ℂ (E.Test ρ)) = chern (i.deg (B.map.deg A)) := by
    have := chern_eq_zero (ρ := ρ) (C := E) (i.form (B.map.form s)) fun y _ m => unit _ (inside y) ((B.map.mem_pt s.mem).2 ((i.mem_pt (B.map.form s).mem).2 m))
    simp only [Map.form_deg] at this
    simp [deg, chern_add, chern_zsmul, this]
  have c₂ : chern (i.deg (∑ i, (B.form i).deg)) r = chern (i.deg (B.form j).deg) r := by
    rw [map_sum, chern_sum, Fintype.sum_eq_single j fun j' n => ?_]
    rw [← i.form_deg, chern_eq_zero _ fun y _ => mt (i.mem_pt (B.form j').mem).2 (off n y)]; rfl
  have : (C.comap (X.cutMap (x j).ideal)).Smooth := smooth_of_all (smooth j)
  have v₁ := congrArg q.pull value
  rw [← Hom.pull_comp _ _ q, hq] at v₁
  simp only [Hom.pull_comp, fixed, map_smul] at v₁ e₁ e₂
  have v₂ := congr(i.pull ((C.hom B.map).pull $sum))
  simp only [map_sub, map_sum, Hom.pull_chern] at v₂
  rw [Fintype.sum_eq_single j fun j' n => by
    rw [← Hom.pull_comp (T j'), ← Hom.pull_comp]
    exact pull_cyc_eq_zero _ (hx j') (fun y => by rw [Map.pt_comp]; exact mt (ex j').le_pt.1 (off n y)) _] at v₂
  rw [c₁] at e₂
  rw [map_sub, chern_sub, c₁] at e₁
  refine ⟨i.gysin (B.form j).deg (l • (δ - i.pull ((C.hom B.map).pull w))), l • i.gysin (B.form j).deg r,
    ⟨F, inferInstance, E, inferInstance, i, _, div, ker, rfl, congrArg _ ?_⟩, ?_⟩
  · rw [map_smul, map_sub, e₂]
    linear_combination (norm := module) -(l • v₂) + (l - 1) • v₁ + (hl * ν) • q.pull (Covering.point _ ρ (generic _) (g j))
  · rw [e₁, map_smul, ← i.gysin_chern, map_sub, chern_sub, ← div.gysin_pull]
    simp only [LinearMap.sub_apply, c₂, map_sub, map_add, map_smul]
    module

theorem exists_denominator (ν : ι → ℚ) (h : ∀ i, 0 < ν i) : ∃ D : ℕ, 0 < D ∧ ∀ i, ∃ N : ℕ, N = D * ν i := by
  refine ⟨∏ i, (ν i).den, Finset.prod_pos fun i _ => (ν i).pos, fun i => ?_⟩
  obtain ⟨c, e⟩ := Finset.dvd_prod_of_mem (fun i => (ν i).den) (Finset.mem_univ i)
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (Rat.num_pos.2 (h i)).le
  exact ⟨n * c, by rw [e]; push_cast; rw [mul_right_comm, Rat.den_mul_eq_num, hn]; simp⟩

theorem exists_datum [IsDomain X.A] {z : ι → X.Point} (hz : ∀ i, z i ∈ C.Z) (smooth : ∀ i, (X.cut (z i).ideal).SmoothAlong ⊥) {j a : ℕ}
    (dim : ∀ i, (z i).dim = j + a) (total : X.dim = j + a + j) (ha : a ≠ 0) {h : X.G} (ample : X.Ample h) :
    ∃ c : ℝ, 0 < c ∧ ∀ μ l f, Eigen C ρ z h a μ f → l * (μ - (-1) ^ j * c) = μ → ∀ i, ∃ (W : Variety k) (_ : W.Projective) (_ : IsDomain W.A)
      (D : W.Covering Γ) (π : D.Hom C) (_ : π.Linear) (s : ℂ), Surjective π.pt ∧ s ≠ 0 ∧ Nonempty (Datum D ρ l ((s * μ) • f i)) := by
  obtain ⟨Q⟩ : Nonempty (Cylinder X (Fin a)) := inferInstance
  have : Nonempty (Fin a) := ⟨0, by omega⟩
  choose r s span using fun i => exists_forms (IsNoetherian.noetherian (z i).ideal)
  have excess i := Point.exists_excess (p := p) (x := Q.level (z i) ∅) (z := Q.slice.pt (z i))
    ((Q.level_dim _).1 ▸ Q.level_strictMono _ Finset.univ_nonempty.empty_ssubset)
    (fun y l => (inferInstance : (C.comap Q.π).Smooth).out y (mem_zeros_of_le (Q.level_mem (hz i) ∅) l)) (Q.smooth_slice (smooth i))
    (by simp [Q.dim, dim, total]; ring) (Q.ample ample one_ne_zero)
  obtain ⟨n, pos, free, gen, excess⟩ := ((Filter.eventually_gt_atTop 0).and (ample.generated.and ((Filter.eventually_all.2 fun i =>
    Filter.eventually_all.2 fun t => ample.eventually_generated (-(s i t).deg)).and (Filter.eventually_all.2 excess)))).exists
  choose ν hν excess using excess
  choose D hD N hN using exists_denominator ν hν
  have ne i : N i ≠ 0 := fun z => (mul_pos (Nat.cast_pos.2 hD) (hν i)).ne' (by rw [← hN, z]; rfl)
  obtain _ | ⟨⟨i₀⟩⟩ := isEmpty_or_nonempty ι
  · exact ⟨1, one_pos, by simp⟩
  have hR : 0 < Fintype.card (Σ i, Fin (N i)) := Fintype.card_pos_iff.2 ⟨i₀, 0, (ne i₀).bot_lt⟩
  obtain ⟨u⟩ : Nonempty (Option (Σ i, Fin (N i)) ↪ k) := ⟨((Fintype.equivFin _).toEmbedding.trans Fin.valEmbedding).trans (Infinite.natEmbedding k)⟩
  have disjoint {t t' x x' y} (l : (Q.shift (-u t)).pt (Q.slice.pt x) ≤ y) (l' : (Q.shift (-u t')).pt (Q.slice.pt x') ≤ y) : t = t' :=
    u.injective (Q.shift_eq (Q.mem_of_le l) (Q.mem_of_le l'))
  have along (t : Σ i, Fin (N i)) : Q.V.SmoothAlong ((Q.shift (-u t)).pt (Q.slice.pt (z t.1))).ideal := fun y l =>
    (inferInstance : (C.comap Q.π).Smooth).out y (mem_zeros_of_le ((Q.shiftHom C _).mem_Z.1 (Q.slice_mem (hz _))) l)
  obtain ⟨B⟩ := (Crossing.of_disjoint along (fun t => (Map.Onto.immersion _).smooth_pt (Q.smooth_slice (smooth _)))
    fun _ _ _ l l' => Option.some_injective _ (disjoint l l')).nonempty_blowUp along fun t e => by
      have := Point.dim_anti (e.trans_le bot_le : _ ≤ Q.V.generic.ideal)
      simp [Q.dim, dim, total] at this; omega
  refine ⟨(a + 1) * Fintype.card (Σ i, Fin (N i)) ^ a / (D * n ^ a), by positivity, fun μ l f e hl i => ?_⟩
  obtain ⟨ξ, w, prim, fixed, sum, value⟩ := (e.nsmul n).middle hz smooth dim total Q (Fintype.card (Σ i, Fin (N i)))
  have ex t := Q.exceptional_shift (B.exceptional t)
  have rest := Q.generated_rest (u.injective.comp (Option.some_injective _)) free ex fun t => ⟨_, _, span t.1, gen t.1⟩
  generalize Fintype.card (Σ i, Fin (N i)) = R at *
  have : B.W.Integral := .of_point (B.surjective Q.V.generic).choose
  have (u : k) : (Q.shiftHom C u).Onto := inferInstanceAs (Q.shift u).Onto
  have : (a + 1 : ℂ) ≠ 0 := by norm_cast
  have : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  have : (D : ℂ) ≠ 0 := by exact_mod_cast hD.ne'
  have : (n : ℂ) ≠ 0 := by exact_mod_cast pos.ne'
  replace sum : ξ = ∑ t : Σ i, Fin (N i), (Q.shiftHom C (u t)).pull ((C.comap Q.π).cyc ρ (Q.slice.pt (z t.1)) (((a + 1) * R ^ a / N t.1 : ℂ) • f t.1)) -
      chern (Q.π.deg (n • h) + R • Q.T.deg) w := by
    simpa only [Q.shift_cyc _ (hz _), map_smul, Fintype.sum_sigma, Finset.sum_const, Finset.card_univ, Fintype.card_fin, Finset.smul_sum,
      ← Nat.cast_smul_eq_nsmul ℂ (N _), smul_smul, mul_div_cancel₀ _ (Nat.cast_ne_zero (R := ℂ).2 (ne _))] using sum
  have (t : Σ i, Fin (N i)) := exists_carries B (fun _ _ _ l l' => Option.some_injective _ (disjoint l l')) (fun t => Q.slice_mem (hz t.1))
    (fun t => Q.smooth_slice (smooth t.1)) (fun t => Q.shiftHom C (u t)) ex sum t (fixed _) (excess t.1)
    (Q.T.form none) (n - R) (by simp [homOver]; module)
    (fun y l m => by
      obtain ⟨_ | s, n⟩ := system_notMem Q.T ((Q.shift (u t)).pt y)
      exacts [n (by simpa [Map.mem_pt _ (Q.T.mem _), Q.shift_val] using m), n (Q.mem_of_le l s)])
    (μ := (-1) ^ a * (n ^ a * μ) * D / ((a + 1) * R ^ a)) (l := l)
    (by rw [Q.dim_slice, dim, pow_add]; push_cast at hl; field_simp at hl ⊢; linear_combination hl)
    (by
      have : (ν t.1 : ℂ) ≠ 0 := by exact_mod_cast (hν _).ne'
      rw [value, smul_smul, show (N t.1 : ℂ) = D * ν t.1 by exact_mod_cast hN _]; congr 2; field_simp)
  choose θ r carries part using this
  refine ⟨B.W, inferInstance, inferInstance, _, (C.hom Q.π).comp (Covering.hom _ B.map), inferInstance, (-1) ^ a * n ^ a, fun x => ?_, by simp [pos.ne'],
    nonempty_datum (w := ∑ t, r t - l • (Covering.hom _ B.map).pull w) (fun t => (ex t).regular.ne_zero)
      (((free.comap Q.π).add (Q.generated.nsmul R)).comap B.map) rest (by rw [← Hom.pull_chern (Covering.hom _ B.map), prim, map_zero]) carries ?_
      (probe_pull_blowUp B (Q.slice_mem (hz i)) (Q.smooth_slice (smooth i)) (by simp [Q.dim, dim]; omega) (Q.shiftHom C (-u none))
        (fun t y l l' => Option.some_ne_none t (disjoint l' (Map.pt_mono _ l))) (Q.ample (ample.nsmul pos.ne') hR.ne')
        (by rw [fixed, value, mul_assoc]))⟩
  · obtain ⟨y, e⟩ := B.surjective (Q.slice.pt x)
    exact ⟨y, by simp [e]⟩
  · have := Finset.sum_congr rfl fun t (_ : t ∈ Finset.univ) => part t
    simp only [Finset.sum_add_distrib, ← Finset.smul_sum, Finset.sum_sub_distrib, ← map_sum, ← chern_sum] at this
    rw [map_sub, sub_add_eq_add_sub, this, sum, map_sub, Hom.pull_chern, map_smul, chern_sub, LinearMap.sub_apply]
    module

end RamanujanBound.Sign
