import Gln.GaussianModel.SteinbergForms.Lifting.Functionals.RoundingHypotheses
import Gln.GaussianModel.SteinbergForms.Lifting.Rounding.Main
import Gln.GaussianModel.SteinbergForms.Lifting.Toric.AlternateSides
import Gln.GaussianModel.SteinbergForms.Lifting.Toric.GeneratedSubmodules
import Gln.GaussianModel.SteinbergForms.Lifting.Toric.QuotientChain
import Gln.GaussianModel.SteinbergForms.Lifting.Koszul.FreeModules

noncomputable section
namespace SteinbergForms.Lifting
open CategoryTheory Limits RamanujanBound Finset Degrees Grid Toric Nets

namespace Toric
variable {r w : ℕ} {K : ℝ} {c : ℕ → ℝ} {C D E : LenCat ℚ}

theorem lagrangeInterpolant_near (r w c) (pos : 0 ≤ K) : ∃ V : ℕ, ∀ {C D : LenCat ℚ} {T : (poly r).Mod C ⥤ D} {P Q : (poly r).Mod C} (u : P ⟶ Q) {e : ℝ}, IsRoundingFunctor w K c T →
    (∀ l ≤ w + r, isoError (u.app l) ≤ e) → poly.defect w Q ≤ e → isoError (T.map u) + K * poly.defect w P ≤ V * e := by
  obtain ⟨V, big⟩ := exists_nat_ge (∑ l ∈ range w, |c l| + K * (3 + 2 * w + 2 * (w * 2 ^ r)))
  refine ⟨V, fun {C D T P Q} u e h near reg => ?_⟩
  have small {l} (m : l ∈ range w) := near l (le_add_right (mem_range.1 m).le)
  have a := (h.exact u (cokernel.π u) fun a => ⟨inferInstance, _, (Mod.exact_iff _).1 (ShortComplex.exact_cokernel u) a⟩).2
  have b : len (T.obj (cokernel u)) ≤ K * #(range w) • e := (h.len_le _).trans (mul_le_mul_of_nonneg_left (sum_le_card_nsmul _ _ _ fun l m => by
    linarith [small m, Mod.len_cokernel u l, isoError_eq (u.app l), rank_le_src (u.app l)]) pos)
  have d : poly.defect w P - poly.defect w Q ≤ #(range w) • #(univ : Finset (Finset (Fin r))) • e :=
    (sum_sub_distrib ..).ge.trans <| sum_le_card_nsmul _ _ _ fun l m => (le_of_abs_le (Mod.abs_homology_sub_le (poly.isChain r l) u)).trans <|
      sum_le_card_nsmul _ _ _ fun I _ => near _ (add_le_add (mem_range.1 m).le (card_finset_fin_le I))
  have s : ∑ l ∈ range w, c l * len (P.obj l) - ∑ l ∈ range w, c l * len (Q.obj l) ≤ (∑ l ∈ range w, |c l|) * e := by
    rw [← sum_sub_distrib, sum_mul]; gcongr 1 with l m; grw [← small m, ← abs_len_sub_le, ← abs_mul, ← le_abs_self, mul_sub]
  have d := mul_le_mul_of_nonneg_left d pos; simp at b d
  linarith [isoError_eq (T.map u), le_of_abs_le (h.len_near P), neg_le_of_abs_le (h.len_near Q), mul_le_mul_of_nonneg_left reg pos,
    mul_le_mul_of_nonneg_right big ((isoError_nonneg _).trans (near 0 zero_le))]

variable {κ : Type} [Fintype κ] [DecidableEq κ] {n H W b V k : ℕ} [NeZero n] {A : Nets κ n} {S : A.Parts} (N : A.Mod C)

theorem rank_le_defect {a : κ → ℕ} (big : ∀ k, n ≤ a k) (d) : ∀ {b X} (f : N.obj b ⟶ X), a + d = b → (∀ k, b k ≤ V) →
    (∀ s ∈ A.sec d, N.act a b s ≫ f = 0) → rank f ≤ (n + 1) ^ (∑ k, d k) * A.defect V N := by
  induction d using degree_induction with rintro _ X f rfl le z
  | zero => simpa [show f = 0 from (Category.id_comp f).symm.trans ((N.act_one a =≫ f).symm.trans (z 1 A.one_mem))] using A.defect_nonneg V N
  | step d k ih =>
    obtain ⟨b, e⟩ := exists_add_of_le (show Pi.single k (n - 1) ≤ a + d from fun l => by have := big l; simp only [Pi.single_apply, Pi.add_apply]; split <;> omega)
    have top : b + Pi.single k n = a + (d + Pi.single k 1) := by rw [← add_assoc, e, add_comm _ b, add_assoc, ← Pi.single_add, Nat.sub_add_cancel NeZero.one_le]
    have := N.rank_le_sum' (A.isChain b k) (X := X); rw [top, add_comm b (Pi.single k (n - 1)), ← e] at this
    grw [this f, A.homology_le_defect N (mem_window.2 fun l => le_self_add.trans ((top.le l).trans (le l))), sum_le_sum fun i _ =>
      ih _ rfl (fun l => le_trans (by simp) (le l)) fun s m => ?_]
    · have := mul_le_mul_of_nonneg_right (one_le_pow₀ (n := ∑ k, d k) (by simp : (1 : ℝ) ≤ n + 1)) (A.defect_nonneg V N)
      simp [sum_add_distrib, pow_succ]; linarith
    rw [← Category.assoc, ← N.act_mul (Forms.mem_hom (A.x_mem k i)) (Forms.mem_hom m)]; exact z _ (add_comm d _ ▸ A.mul_mem (A.x_mem k i) m)

structure Rough (S : A.Parts) (H w : ℕ) (K : ℝ) (c : ℕ → ℝ) (b V k : ℕ) (N : A.Mod C) (M P : ℕ → A.Mod D) : Prop where
  rounds : ∃ (T : _ ⥤ D) (_ : T.Additive), IsRoundingFunctor w K c T ∧ ∃ (X : A.Mod D) (p : X ⟶ (A.grid.rays H N).map T) (q : X ⟶ M k), Inherits X N ∧
    (∀ a ∈ window κ b, isoError (p.app a) + isoError (q.app a) ≤ V * A.defect V N) ∧
      ∀ a ∈ window κ (b + n), Epi (q.app a) ∧ len (X.obj a) ≤ V * A.size V N
  zero (a : κ → ℕ) : len ((M 0).obj a) = 0
  inherits : Inherits (M k) N
  ext : ∀ j < k, (P j).Ext (M (j + 1)) (M j)
  regular : ∀ j < k, A.defect b (P j) = 0
  side : ∀ j < k, (P j).Kills (S.ideal j.bodd)

variable {N} in
theorem rough_of_map (F : LenFunctor ℚ C E 1) {M P : ℕ → A.Mod D} (h : Rough S H w K c b V k (N.map F.toFunctor) M P) : Rough S H w K c b V k N M P := by
  have inh {X : A.Mod D} (h : Inherits X (N.map F.toFunctor)) : Inherits X N := fun d s m z => h d s m fun a => by simp [z]
  obtain ⟨T, _, t, X, p, q, i, near, size⟩ := h.rounds
  refine { h with inherits := inh h.inherits, rounds := ⟨Mod.mapFunctor _ F.toFunctor ⋙ T, inferInstance, ⟨fun u v e => t.exact _ _ fun a => ?_,
    fun P => (t.len_le _).trans (by simp [len_obj F.toFunctor]), fun P => ?_⟩, X, ⟨p.app, fun m => (p.comm m).trans ?_⟩, q, inh i,
    fun a m => (near a m).trans (by rw [A.defect_map, one_mul]), by rwa [A.size_map, one_mul] at size⟩ }
  · obtain ⟨_, _, e⟩ := e a; exact ⟨F.map_epi _, _, e.map F.toFunctor⟩
  · simpa [len_obj F.toFunctor, poly.defect, Mod.homology_map] using t.len_near (P.map F.toFunctor)
  · simp only [m, ↓reduceDIte]; rfl

variable (S W) in
abbrev constant : (alternate S W).Mod C := N.comap _ (.id A.B) (fun α => A.grid.level ((W + n + 1) * 2) α.1.2 α.2) alternate_hom

variable (S W) in
theorem exists_quotients [CauchyComplete C] (tor : ∀ a, N.act a a (S.ϖ ^ k) = 0) : ∃ (M Q : (alternate S W).Mod C) (ι : M ⟶ constant W S N) (π : M ⟶ Q),
    Mono ι ∧ (∀ α : _ × ℕ, α.2 ≤ 1 → IsIso (ι.app α)) ∧ (∀ a l, IsIso (π.app ((2 * k, a), l))) ∧ (∀ a l, len (Q.obj ((0, a), l)) = 0) ∧
    (∀ γ l, 2 ≤ l → Epi (biproduct.desc fun i => Q.act (γ, l) (γ, l + 1) ((alternate S W).x i))) ∧ ∀ j a l, Epi (Q.act ((j + 1, a), l) ((j, a), l) 1) := by
  obtain ⟨M, ι, _, iso, gen⟩ := exists_generated (constant W S N) (·.2 ≤ 1)
  obtain ⟨U, u, _, first, span⟩ := exists_generated M (·.1.1 = 0)
  refine ⟨M, _, ι, cokernel.π u, ‹_›, iso, fun a l => ?_, fun a l => ?_, fun γ l two => ?_, fun j a l => ?_⟩
  · suffices u.app ((2 * k, a), l) = 0 from isIso_of_epi_of_len_le _ (by simp [Mod.len_cokernel, this])
    refine span _ _ ?_; rintro ⟨⟨_, b⟩, o⟩ (rfl : _ = 0) s m
    rw [u.comm m, Mod.act_eq_zero_of_mono ι m, comp_zero]
    obtain rfl | ⟨l, rfl, p⟩ := Levels.hom_cases m; · simp
    have mem {s} (p : s ∈ (alternate S W).sec (0, b) (2 * k, a) l) := Levels.mem_hom (a := o) p rfl
    clear m
    induction p using Submodule.span_induction with
    | zero => simp
    | add _ _ p q x y => rw [Mod.act_add _ (mem p) (mem q), x, y, zero_add]
    | smul c _ p x => rw [Mod.act_smul _ c (mem p), x, smul_zero]
    | mem _ p =>
      obtain ⟨e, p, q, c, d, s, z, t, x, y, v, le, eq, rfl⟩ := p
      obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le (show k ≤ e by dsimp only at le; omega)
      have : Between W b a (2 * l) (S.ϖ ^ e * (s * z * t)) := by simpa [eq] using (between (pow_mem_sec (S := S) e)).mul ((x.mul (between y)).mul v)
      rw [pow_add, mul_assoc]; exact (N.act_mul (Forms.mem_hom (pow_mem_sec k) (_root_.add_zero _)) (this.hom o)).trans (by rw [tor, comp_zero])
  · have := first ((0, a), l) rfl; rw [Mod.len_cokernel, rank_of_epi, sub_self]
  · refine Preadditive.epi_of_cancel_zero _ fun g z => zero_of_epi_comp ((cokernel.π u).app _) (gen _ _ ?_)
    rintro ⟨α, o⟩ le s m; dsimp only at le
    obtain rfl | ⟨d, e, p⟩ := Levels.hom_cases m; · simp
    obtain rfl : d = l - o + 1 := by omega
    obtain ⟨t, mem, rfl⟩ := (alternate S W).generates (by omega) s p
    have x i := Levels.mem_hom (a := l) ((alternate S W).x_mem γ i) rfl; have y i := Levels.mem_hom (a := o) (b := l) (mem i)
    rw [M.act_sum _ fun i => (alternate S W).degrees.mul_mem (x i) (y i), Preadditive.sum_comp]; refine sum_eq_zero fun i _ => ?_
    have := biproduct.ι _ i ≫= z; rw [biproduct.ι_desc_assoc, comp_zero] at this
    rw [M.act_mul (x i) (y i), Category.assoc, (cokernel.π u).comm_assoc (x i), this]; simp
  · refine Preadditive.epi_of_cancel_zero _ fun g z => zero_of_epi_comp ((cokernel.π u).app _) (gen _ _ ?_)
    rintro ⟨⟨i, b⟩, o⟩ le s m
    obtain rfl | ⟨d, e, p⟩ := Levels.hom_cases m; · simp
    have one {i j} (a l) (h : j ≤ i) := Levels.mem_hom (a := l) (b := l) (mem_alternate (S := S) (W := W) (A.degrees.one_mem a) h)
    have x := one b o (le_self_add : i ≤ i + (j + 1)); have y := one a l j.le_succ
    have : IsIso (M.act ((i + (j + 1), b), o) ((i, b), o) 1) :=
      have := fun i => iso ((i, b), o) le
      IsIso.of_isIso_fac_right ((ι.comm x).trans ((_ ≫= N.act_one _).trans (Category.comp_id _)))
    refine zero_of_epi_comp (M.act ((i + (j + 1), b), o) _ 1) ?_
    rw [reassoc_of% M.act_comm (.one_left s) x m (Levels.mem_hom (alternate_back le_add_self p) e) y, (cokernel.π u).comm_assoc y, z]; simp

end Toric

theorem Toric.exists_rough (κ : Type) [Fintype κ] [DecidableEq κ] (n b : ℕ) [NeZero n] : ∃ H w K c V, ∑ j ∈ range w, c j = 1 ∧
    ∀ {A : Nets κ n} (S : A.Parts) {C : LenCat ℚ} (N : A.Mod C) (k : ℕ), (∀ a, N.act a a (S.ϖ ^ k) = 0) →
      ∃ (D : LenCat ℚ) (M P : ℕ → A.Mod D), Rough S H w K c b V (2 * k) N M P := by
  let H := (b + n + n + 1) * 2; let r := count κ n H
  obtain ⟨w, K, c, pos, one, round⟩ := exists_rounding (two_le_count κ n H)
  obtain ⟨V₁, near⟩ := lagrangeInterpolant_near r w c pos.le; obtain ⟨V₂, ray⟩ := defect_ray.{0, 0} κ n H w
  obtain ⟨V₃, e₃⟩ : ∃ V, V = (n + 1) ^ (∑ _ : κ, H * (w + r)) + V₂ := ⟨_, rfl⟩
  obtain ⟨V, eV⟩ : ∃ V, V = V₁ * V₃ + (b + V₂) + (b + n + H * (w + r)) + ⌈K * w⌉₊ := ⟨_, rfl⟩
  refine ⟨H, w, K, c, V, one, fun {A} S C N k tor => ?_⟩
  wlog _ : CauchyComplete C generalizing C
  · obtain ⟨E, h, ⟨F⟩⟩ := exists_complete C; obtain ⟨D, M, P, h⟩ := this E (N.map F.toFunctor) (by simp [tor]) h
    exact ⟨D, M, P, rough_of_map F h⟩
  obtain ⟨X, Q, ι, π, _, low, last, first, gen, epi⟩ := exists_quotients (b + n) S N tor
  obtain ⟨R⟩ := round (alternate S (b + n)) Q
  have three : 3 ≤ count κ n H := by
    unfold count; exact Nat.add_le_add_right (card_pos.2 ⟨fun _ => Pi.single 0 H, by simp [Nat.mem_antidiagonalTuple]⟩) 2
  have iso γ : IsIso (R.p.app γ) := R.isIso fun l _ _ => gen γ l (by omega)
  let step (M : Degrees.Mod.{0, 0} (alternate S (b + n)).base R.D) (j : ℕ) : A.Mod R.D := M.comap _ (.id A.B) (j, ·) fun m => mem_alternate m
  have one j a : 1 ∈ (alternate S (b + n)).sec (j + 1, a) (j, a) 0 := mem_alternate (A.degrees.one_mem a)
  let down j : step R.M (j + 1) ⟶ step R.M j :=
    ⟨fun a => R.M.act (j + 1, a) (j, a) 1, fun m => R.M.act_comm (.one_right _) (mem_alternate m) (one _ _) (one _ _) (mem_alternate m)⟩
  have short j : Mod.IsShort (kernel.ι (down j)) (down j) :=
    have := Mod.epi_of_app (down j) fun a => (epi_iff_rank _).2 <| (rank_le_tgt _).antisymm <| sub_nonpos.1 <|
      (rounding_coker R (one j a) (iso _) (iso _)).trans_eq (mul_eq_zero_of_right _ (sum_eq_zero fun l _ => by rw [rank_of_epi, sub_self]))
    Mod.isShort_kernel _
  have reg j : A.defect b (step R.M j) = 0 :=
    sum_eq_zero fun a m => sum_eq_zero fun k _ => R.regular (alternate_isNet j (by simpa using mem_window.1 m) k)
  let φ a : (alternate S (b + n)).ray Q (2 * k, a) ⟶ A.grid.ray H N a := ⟨fun l => inv (π.app ((2 * k, a), l)) ≫ ι.app _, fun {l l' p} m => by
    have m := (alternate S (b + n)).eval_hom (2 * k, a) m
    refine (cancel_epi (π.app ((2 * k, a), l))).1 ((π.comm_assoc m _).symm.trans ?_); simpa using! ι.comm m⟩
  have comm {a a' s} (m : s ∈ A.hom a a') l : Q.act ((2 * k, a), l) ((2 * k, a'), l) s ≫ (φ a').app l = (φ a).app l ≫ N.act _ _ s := by
    have m := Levels.mem_hom (a := l) (b := l) (mem_alternate (S := S) (W := b + n) (i := 2 * k) m le_rfl)
    refine (cancel_epi (π.app ((2 * k, a), l))).1 ((π.comm_assoc m _).symm.trans ?_); simpa [φ] using! ι.comm m
  have kills {d s} (m : s ∈ A.sec d) (z : ∀ a, N.act a (a + d) s = 0) a l : Q.act ((2 * k, a), l) ((2 * k, a + d), l) s = 0 := by
    have : Mono ((φ (a + d)).app l) := mono_comp (inv (π.app _)) (ι.app _)
    refine zero_of_comp_mono ((φ (a + d)).app l) ((comm (Forms.mem_hom m) l).trans ((_ ≫= ?_).trans comp_zero))
    change N.act (a + _) (a + d + _) s = 0; rw [add_right_comm, z]
  refine ⟨R.D, step R.M, fun j => kernel (down j), ⟨R.T, inferInstance, ⟨R.exact, R.len_le, R.len_near⟩, step R.P (2 * k),
    ⟨fun a => R.p.app _ ≫ R.T.map (φ a), fun {a a' s} m => ?_⟩, ⟨fun _ => R.q.app _, fun m => R.q.comm (mem_alternate m)⟩, fun d s m z a => ?_, fun a m => ?_,
    fun a m => ⟨R.epi _, ?_⟩⟩, fun a => ?_, fun d s m z a => R.kills (mem_alternate (Forms.mem_hom m)) (kills m z a), fun j _ => ⟨_, _, short j⟩,
    fun j _ => (A.defect_nonneg ..).antisymm' (by simpa [reg] using (A.defect_short b (short j)).1), fun j _ a d s m => ?_⟩
  · have o := mem_alternate (S := S) (W := b + n) (i := 2 * k) m le_rfl
    refine (R.p.comm_assoc o _).trans (.trans (_ ≫= ?_) (Category.assoc ..).symm)
    simp only [m, o, ↓reduceDIte, ← R.T.map_comp]; exact congrArg _ (Mod.hom_ext (comm m))
  · have o := mem_alternate (S := S) (W := b + n) (i := 2 * k) (Forms.mem_hom (a := a) m rfl) le_rfl
    refine zero_of_comp_mono (R.p.app _) ((R.p.comm o).trans ?_)
    simp [o, show Levels.rayMap _ Q o = 0 from Mod.hom_ext (kills m z a)]
  · have p := A.defect_nonneg V N
    have := near (φ a) (e := V₃ * A.defect V N) ⟨R.exact, R.len_le, R.len_near⟩ (fun l le => ?_) (by
      grw [ray, A.grid_defect_le V₂ N m]; gcongr; exacts [A.defect_nonneg .., by omega, A.defect_mono N (by omega)])
    · have le := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).2 (show V₁ * V₃ ≤ V by omega)) p; push_cast at le
      change isoError (R.p.app _ ≫ R.T.map (φ a)) + isoError (R.q.app _) ≤ _
      linarith [isoError_comp_le (R.p.app _) (R.T.map (φ a)), R.near (2 * k, a)]
    refine (isoError_iso_comp (inv (π.app ((2 * k, a), l))) (ι.app _)).trans_le ?_
    obtain _ | l := l; · have := low ((2 * k, a), 0) zero_le; rw [isoError_of_isIso]; positivity
    rw [isoError, len_kernel, rank_of_mono, sub_self, zero_add, ← rank_of_epi (cokernel.π _)]
    refine (rank_le_defect N (V := V) (a := A.grid.level H a 1) (fun i => show n ≤ a i + H * 1 by omega)
      (fun _ => H * l) (cokernel.π (ι.app ((2 * k, a), l + 1)))
      (by ext; simp [level]; ring) (fun o => (add_le_add (mem_window.1 m o) (Nat.mul_le_mul_left H le)).trans (by omega)) fun s h => ?_).trans ?_
    · have o := Levels.mem_hom (a := 1) (b := l + 1) (Between.mem (S := S) (W := b + n) (a := a) (l := l) (i := 2 * k)
        ⟨.inr le_rfl, _, h, fun _ => congrArg _ (mul_assoc ..)⟩ le_rfl)
      have := low ((2 * k, a), 1) le_rfl
      exact zero_of_epi_comp (ι.app ((2 * k, a), 1)) ((ι.comm_assoc o _).symm.trans (by simp))
    · gcongr; norm_cast; exact e₃ ▸ le_add_right (by gcongr <;> omega)
  · refine (len_le_of_mono (R.p.app (2 * k, a))).trans ((R.len_le _).trans ?_)
    grw [sum_le_card_nsmul _ _ (A.size V N) fun l o => ?_]
    · rw [card_range, nsmul_eq_mul, ← mul_assoc]; exact mul_le_mul_of_nonneg_right (Nat.ceil_le.1 (by omega)) (A.size_nonneg ..)
    exact (len_le_of_mono (inv (π.app ((2 * k, a), l)) ≫ ι.app _)).trans (A.len_le_size N (mem_window.2 fun i =>
      (add_le_add (mem_window.1 m i) (Nat.mul_le_mul_left H (le_add_right (c := r) (mem_range.1 o).le))).trans (by omega)))
  · have := R.epi (0, a)
    exact (len_nonneg _).antisymm' ((len_le_of_epi (R.q.app (0, a))).trans ((len_le_of_mono (R.p.app _)).trans ((R.len_le _).trans (by simp [first]))))
  have e := R.M.act_mul (side_mem m) (one j a); rw [mul_one] at e
  refine zero_of_comp_mono ((kernel.ι (down j)).app _) (((kernel.ι (down j)).comm (Forms.mem_hom ((S.isIdeal _).le _ m))).trans ?_)
  exact (_ ≫= e).trans ((Category.assoc ..).symm.trans ((congr($(kernel.condition (down j)).app a) =≫ _).trans zero_comp))

end SteinbergForms.Lifting
