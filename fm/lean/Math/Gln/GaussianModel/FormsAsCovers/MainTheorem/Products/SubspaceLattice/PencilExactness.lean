import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.SubspaceLattice.GeneratedModule

noncomputable section

namespace FormsAsCovers.Summit.Products.Lat

open CategoryTheory GaussianFoundations.Laurent QuaternionForms Grand Grand.Limit RamanujanBound Filter Topology Products.Union Tests.Filtration
open Summit.Model (dim)

variable {P ι : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {H : (convex P).Convex} {F : Frame ι X H} {e g : Point} {W : Stage F}
  {N : W.Sub} {I J : W.Part} {𝒟 : Family W}

open Stage

section

variable {Y : X.Over} {M : Y.Mod H} (Z : GradedSubmodules M)

theorem gauge_step {G B S R α : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] [Ring R] [Fintype α]
    {M : GrMod 𝒜 (ModuleCat.{0} R)} (Γ : Gauge R) (A N : GradedSubmodules M) (a : α → G) (x) :
    Γ (Summit.Model.block (GradedSubmodules.step A N) a a x).range ⊥ = Γ ((Submodule.pi .univ (N.1 <| a ·)).map (Summit.Model.block M a a x)) (.pi .univ (A.1 <| a ·)) := by
  let q : (∀ T, M.obj (a T)) →ₗ[R] ∀ T, M.obj (a T) ⧸ A.1 (a T) := .piMap fun T => (A.1 (a T)).mkQ
  let i : (∀ T, (GradedSubmodules.step A N).obj (a T)) →ₗ[R] ∀ T, M.obj (a T) ⧸ A.1 (a T) := .piMap fun T => Submodule.subtype _
  have ker : q.ker = .pi .univ (A.1 <| a ·) := by ext; simp [q, funext_iff]
  have inj : Function.Injective i := .piMap fun _ => Subtype.val_injective
  rw [← ker, ← Gauge.map_bot, ← Γ.map_eq inj, Submodule.map_bot]; congr 1
  have comm (w : ∀ T, (GradedSubmodules.step A N).obj (a T)) (v : ∀ T, M.obj (a T)) (e : ∀ T, (w T).1 = Submodule.Quotient.mk (v T)) :
      i (Summit.Model.block _ a a x w) = q (Summit.Model.block _ a a x v) := by
    ext U; simp only [i, q, LinearMap.coe_piMap, Pi.map_apply, Summit.Model.block_apply, map_sum]
    exact Finset.sum_congr rfl fun T _ => congrArg ((GradedSubmodules.quot A).act _ _ _) (e T)
  apply le_antisymm
  · rintro _ ⟨_, ⟨w, rfl⟩, rfl⟩
    choose v m e using fun T => (w T).2
    exact ⟨_, ⟨v, fun T _ => m T, rfl⟩, (comm w v fun T => (e T).symm).symm⟩
  · rintro _ ⟨_, ⟨v, m, rfl⟩, rfl⟩; exact ⟨_, ⟨_, rfl⟩, comm (fun T => ⟨_, v T, m T trivial, rfl⟩) v fun _ => rfl⟩

theorem dim_step (A : GradedSubmodules M) (a) : dim (GradedSubmodules.step A Z) a = xs (Z.1 a) (A.1 a) :=
  (dim_eq a).trans (congrArg ENNReal.toReal ((Rk.top_bot_subtype _).trans ((Rk.map_bot ..).trans (congrArg _ (Submodule.ker_mkQ _)))))

theorem blockRank_step (A : GradedSubmodules M) {α : Type} [Fintype α] (a : α → Deg H) (x) :
    Model.blockRank (GradedSubmodules.step A Z) a a x = xs (.map (Model.block M a a x) (.pi .univ (Z.1 <| a ·))) (.pi .univ (A.1 <| a ·)) := congrArg ENNReal.toReal (gauge_step Rk A Z a x)

theorem blockRank_stepBot {α : Type} [Fintype α] (a : α → Deg H) (x) :
    Model.blockRank (GradedSubmodules.step ⊥ Z) a a x = xs (.pi .univ fun i => Z.1 (a i)) (Model.block M a a x).ker := by
  rw [blockRank_step, relLength_map_left]; simp only [GradedSubmodules.bot_apply, Submodule.pi_univ_bot, Submodule.comap_bot]

theorem le_blockRank [∀ a, Module.Finite Y.Cᵐᵒᵖ (M.obj a)] (r : ℕ → Deg H) (z : Fin 2 → Subring.center (Y.all.Alg H))
    (inj : Function.Injective (LinearMap.pi fun j => (M.act (r 0) (r 1) (z j)).hom)) : xs (Z.1 (r 0)) ⊥ + xs (⨆ j, (Z.1 (r 1)).map (M.act _ (r 2) (z j)).hom) ⊥ ≤
      Model.blockRank (GradedSubmodules.step ⊥ Z) (r ·.card) (r ·.card) fun U T => (Koszul.coef z U T).1 := by
  rw [blockRank_stepBot]
  set D := Model.block M (r ·.card) (r ·.card) fun U T => (Koszul.coef z U T).1
  set S := Submodule.pi .univ fun T : Finset (Fin 2) => Z.1 (r T.card)
  let i := LinearMap.single Y.Cᵐᵒᵖ fun T : Finset (Fin 2) => M.obj (r T.card)
  let top : _ →ₗ[Y.Cᵐᵒᵖ] M.obj (r 2) := .proj (φ := fun T : Finset (Fin 2) => M.obj (r T.card)) .univ ∘ₗ D
  have e T v U {x} (h : (Koszul.coef z U T).1 = x) : D (i T v) U = M.act _ (r U.card) x v := by
    rw [Model.block_apply, Finset.sum_eq_single T] <;> simp +contextual [i, h]
  have mem T {v} (m : v ∈ Z.1 _) : i T v ∈ S := Submodule.le_comap_single_pi (fun T : Finset (Fin 2) => Z.1 (r T.card)) m
  have a : xs (⨆ j, (Z.1 (r 1)).map (M.act _ (r 2) (z j)).hom) ⊥ ≤ xs (S.map top) ⊥ := relLength_mono₂ (iSup_le <| Fin.forall_fin_two.2
    ⟨fun _ ⟨v, m, h⟩ => ⟨_, mem {1} m, (e {1} v .univ (by simp +decide [Koszul.coef, Koszul.sign])).trans h⟩, fun _ ⟨v, m, h⟩ =>
      ⟨_, mem {0} (neg_mem m), (e {0} (-v) .univ (x := -z 1) (by simp +decide [Koszul.coef, Koszul.sign])).trans (show M.act (r 1) (r 2) (-z 1) (-v) = _ by simpa using h)⟩⟩) le_rfl
  have b : xs ((Z.1 _).map (i ∅)) D.ker ≤ xs (S ⊓ top.ker) D.ker := relLength_mono₂ (Submodule.map_le_iff_le_comap.2 fun v m =>
    ⟨mem ∅ m, (e ∅ v .univ (x := 0) (by simp +decide [Koszul.coef])).trans (by rw [map_zero]; rfl)⟩) le_rfl
  have c : D.ker.comap (i ∅) = ⊥ := bot_unique fun v m => (map_eq_zero_iff _ inj).1 (funext fun j =>
    (e ∅ v {j} (by simp [Koszul.coef, Koszul.sign])).symm.trans (congrFun m {j}))
  rw [relLength_map_left, Submodule.comap_bot, relLength_eq_sub_inf S] at a
  rw [relLength_map_left, c, relLength_eq_sub_inf (S ⊓ _), inf_assoc, inf_of_le_right (show D.ker ≤ top.ker from LinearMap.ker_le_ker_comp D _)] at b
  rw [relLength_eq_sub_inf S]; exact (add_le_add b a).trans_eq (by ring)

end

namespace Stage

variable (x : F.Axis) (t : ℚ≥0)

theorem divides_vertex (n) : Divides (W.Y n) (fun j => (W.vertex x t j).1 n) (F.deg (x.i.by t) n) ↑(((d + 1 : ℝ) ^ Fintype.card (Fin (x.r + 1))) • F.deg (x.i.by t) n) := by
  convert divides_units (W.Y n) (x.greatest t n) with j
  all_goals first | rfl | exact congrArg (Lat.unit _) (by rw [Finset.sum_eq_single j] <;> simp +contextual)

variable (W) in
abbrev koszul (n) (a : Finset (Fin (x.r + 1)) → Deg H) :=
  Model.block (W.M n) a a fun U T => (Koszul.coef (fun j => (W.Y n).all.cen (F.deg (x.i.by t) n) ((W.vertex x t j).1 n)) U T).1

theorem ker_koszul (g n) : (W.koszul x t n fun T => F.deg (g + T.card • x.i.by t) n).ker = (W.koszul x t n fun T => F.deg (g + T.card • x.i.by t) n).range := by
  refine Eq.subst (motive := fun a => (W.koszul x t n a).ker = (W.koszul x t n a).range) (a := fun T => F.deg g n + T.card • F.deg (x.i.by t) n) (funext fun T => ?_)
    ((divides_vertex x t n).exact (W.isTame.regular n) (F.convex_deg g n) (F.convex_deg ..)).linearMap_ker_eq
  rw [F.deg_add, ← Nat.cast_smul_eq_nsmul ℚ≥0 _ (x.i.by t), F.deg_smul, NNRat.cast_natCast, Nat.cast_smul_eq_nsmul]

def exactnessDefectAt (g : Point) (A N : W.Sub) (n : ι) : ℝ := letI a (T : Finset (Fin (x.r + 1))) := F.deg (g + T.card • x.i.by t) n
  (∑ T, dim (GradedSubmodules.step (A n) (N n)) (a T) - 2 * Model.blockRank (GradedSubmodules.step (A n) (N n)) a a fun U T =>
    (Koszul.coef (fun j => (W.Y n).all.cen (F.deg (x.i.by t) n) ((W.vertex x t j).1 n)) U T).1) / W.unit n

theorem exactnessDefectAt_eq (g) (A N : W.Sub) (n) : letI a (T : Finset (Fin (x.r + 1))) := F.deg (g + T.card • x.i.by t) n
    exactnessDefectAt x t g A N n = (xs (.pi .univ ((N n).1 <| a ·)) (.pi .univ ((A n).1 <| a ·)) -
      2 * xs (.map (W.koszul x t n a) (.pi .univ ((N n).1 <| a ·))) (.pi .univ ((A n).1 <| a ·))) / W.unit n := by
  simp only [exactnessDefectAt, dim_step, blockRank_step, relLength_pi₂]

theorem exactnessDefectAt_nonneg (g) (N : W.Sub) (n) : 0 ≤ exactnessDefectAt x t g ⊥ N n := by
  have e := ker_koszul (W := W) x t g n
  simp only [exactnessDefectAt_eq, Pi.bot_apply, GradedSubmodules.bot_apply, Submodule.pi_univ_bot]
  set S := Submodule.pi .univ fun T : Finset (Fin (x.r + 1)) => (N n).1 (F.deg (g + T.card • x.i.by t) n)
  have l : S.map (W.koszul x t n _) ≤ S := Submodule.map_le_iff_le_comap.2 fun v m U _ => by
    rw [Model.block_apply]; exact sum_mem fun T _ => GradedSubmodules.act_mem _ (m T trivial) _ _
  generalize W.koszul x t n _ = D at *
  exact div_nonneg (by linarith [relLength_mono₂ (le_inf l (e ▸ LinearMap.map_le_range : _ ≤ D.ker)) (le_refl ⊥), (relLength_map_left D S ⊥).trans (relLength_eq_sub_inf S D.ker)]) (W.pos n).le

end Stage

namespace Family

theorem Def.excess_add_slow_of_definable (h : W.plain.Def g I) (k : W.plain.Def g J) (t) : exc (g + Dir.slow.by t) I J = (1 + t / g .slow) * exc g I J := by
  have p : (g .slow : ℝ) ≠ 0 := NNRat.cast_ne_zero.2 (h.has.pos _).ne'
  simp only [exc]; field_simp; linarith [(h.sup k).size_slow t, k.size_slow t]

theorem Def.kernel_slow (h : 𝒟.Def g I) (k : 𝒟.Def g J) (fine : 𝒟.IsFine) (z : e .slow = 0) (t) :
    𝒟.kernel (g + Dir.slow.by t) e I J = (1 + t / g .slow) * 𝒟.kernel g e I J := by
  rw [kernel, kernel, Real.mul_iInf_of_nonneg (by positivity)]
  exact iInf_congr fun s => (fine.plain (k.inf (s.inf_induction (p := 𝒟.Def g) (.top h.has) (fun _ a _ => a.inf)
    fun x _ => .comap z (fine.scalar x) h.has (h.span fine z)))).excess_add_slow_of_definable (fine.plain h) t

theorem Def.sits_pencil (h : W.plain.Def g I) (t) : Sits (g + Dir.slow.by t + Dir.slow.by t) I (⨆ j, (W.vertex F.slowAxis t j).endo.map I) :=
  .of_frequently <| ((eventually_mem I).and_frequently h.frequently).mono fun N ⟨m, f⟩ => by
    obtain ⟨g, j, k, u, rfl, rfl⟩ := f.exists_unit t
    have := u.slow_onto (j + k + k)
    rw [Onto, show F.deg g + F.deg _ = F.deg (g + Dir.slow.by (j * g .slow) + Dir.slow.by (k * g .slow) + Dir.slow.by (k * g .slow)) from
      funext fun n => by simp [F.deg_add, add_mul, Pi.single_add, add_assoc]] at this
    refine Sits.mono (tendsto_nhds_unique (tendsto_excess₂ ..) this).le le_rfl (Order.Ideal.principal_le_iff.2 ?_)
    rw [← Finset.sup_univ_eq_iSup (f := fun l => (W.slowUnit _ _ l).central.push N), Order.Ideal.finsetSup_mem_iff]
    intro l _
    obtain ⟨i, l', e⟩ : ∃ (i : Fin 2) (l' : Fin (j + k + 1)), l.1 = l' + i * k :=
      if h : l < k then ⟨0, ⟨l, by omega⟩, by simp⟩ else ⟨1, ⟨l - k, by omega⟩, by simp; omega⟩
    refine le_iSup (fun j => (W.vertex F.slowAxis _ j).endo.map I) i ⟨_, I.lower ((W.slowUnit (g .slow) _ l').push_le N) m, ?_⟩
    rw [← Scalar.push_mul]
    have key {e e'} (x : W.Scalar e) (y : W.Scalar e') (h : e = e') (k : x.1 = y.1) : x.central.push N ≤ y.endo.push N := by cases h; cases Subtype.ext k; exact le_rfl
    refine key _ _ (by simp [add_mul, Pi.single_add]) (funext fun n => .trans (congrArg (Lat.unit _) ?_) (unit_add ..))
    fin_cases i <;> simp [e] <;> module

theorem Def.fault_slow (h : W.plain.Def g I) (near : ∀ t, gap (g + Dir.slow.by t) (.principal N) I = 0) (t) : fault (W.vertex F.slowAxis t) g ⊥ N = 0 := by
  let r (k : ℕ) := g + k • Dir.slow.by t
  have row k : r k = g + Dir.slow.by (k * t) := by simp [r, ← Pi.single_smul, -nsmul_eq_mul]; simp
  have gap k := gap_eq_zero.1 (row k ▸ near _)
  have size k : N.size (r k) = (1 + k * t / g .slow) * I.size g := by
    rw [← N.size_principal, (gap k).1.size_le.antisymm (gap k).2.size_le, row]
    have := h.size_slow (k * t); push_cast at this; field_simp [(h.has.pos .slow).ne']; linarith
  have onto : N.size (r 2) ≤ Sub.size (⨆ j, (W.vertex F.slowAxis t j).endo.push N) (r 2) := by
    have e : r 2 = r 1 + Dir.slow.by t := by simp only [r]; abel
    rw [← N.size_principal, ← Sub.size_principal]
    refine ((gap 2).1.trans (e ▸ .trans (by simpa [r] using h.sits_pencil t) (.iSup_le fun j => ?_))).size_le
    exact Sits.mono (((W.vertex F.slowAxis t j).excess_scalar_map_le ..).trans (gap 1).2) le_rfl
      ((Endo.map_principal ..).trans_le (Order.Ideal.principal_le_iff.2 (le_iSup (fun j => (W.vertex F.slowAxis t j).endo.push N) j)))
  have lim := (((N.tendsto_size (r 1)).const_mul 2).add (N.tendsto_size (r 2))).sub ((N.tendsto_size (r 0)).add
    ((Sub.tendsto_size (r 2) (⨆ j, (W.vertex F.slowAxis t j).endo.push N)).const_mul 2))
  rw [← onto.antisymm (Sub.size_mono _ (iSup_le fun _ => Scalar.push_le _ N))] at lim
  refine Tendsto.limUnder_eq (squeeze_zero (fun n => exactnessDefectAt_nonneg F.slowAxis t g N n) (fun n => ?_) (by convert lim using 2; simp only [size]; push_cast; ring))
  have step k : F.deg (r k) n + F.deg (Dir.slow.by t) n = F.deg (r (k + 1)) n := by rw [← F.deg_add, add_assoc, ← succ_nsmul]
  have := le_blockRank (N n) (fun k => F.deg (r k) n) (fun j => (W.Y n).all.cen (F.deg (Dir.slow.by t) n) ((W.vertex F.slowAxis t j).1 n))
    (Model.injective_of_noZero ((W.isTame.regular n).ray (F.convex_deg ..)) (fun j => eq_sub_of_add_eq' (step 0) ▸ of_mem ..)
      (divides_vertex F.slowAxis t n).noZero)
  simp only [term_eq, ← mul_div_assoc, ← add_div, ← sub_div, dim_step, Pi.bot_apply, GradedSubmodules.bot_apply, Sub.iSup_apply, Scalar.push_apply _ _ (step 1)]
  refine div_le_div_of_nonneg_right ((sub_le_sub_left (mul_le_mul_of_nonneg_left this zero_le_two) _).trans_eq ?_) (W.pos n).le
  rw [← Finset.powerset_univ, Finset.sum_powerset_apply_card fun k => xs ((N n).1 (F.deg (r k) n)) ⊥]
  simp [Finset.sum_range_succ, cen]; ring

end Family

end FormsAsCovers.Summit.Products.Lat
