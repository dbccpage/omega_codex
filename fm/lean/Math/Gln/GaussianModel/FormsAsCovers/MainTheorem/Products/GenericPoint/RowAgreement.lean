import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.GenericPoint.KoszulHomologyWeights
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.GenericPoint.ComplexAlongPencils

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

namespace FormsAsCovers.Summit.Products.Rough.Remote

open CategoryTheory GaussianFoundations.Laurent QuaternionForms RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large Finset Submodule
open Transport.Frame (rowsOf irreg irreg_nonneg)
open Language.Thick (coh)
open GenericFibreTheory.Rational (toQuot serreQuotientLength_congr)
open Transport (rowsIso)
open scoped ENNReal

variable {G B S K : Type} [AddCommGroup G] [DecidableEq G] [Module ℝ G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] [OpField K] {r k s : ℕ}
  {𝔸 : Axes 𝒜 r} {M : GrMod 𝒜 (ModuleCat.{0} Kᵐᵒᵖ)} {Q : 𝔸.Mod Kᵐᵒᵖ} {z : Fin k → Subring.center B} {a e : G} {δ n : ℝ}

theorem ofReal_ex {V : Type} [AddCommGroup V] [Module Kᵐᵒᵖ V] [h : Finite' K V] {U W : Submodule Kᵐᵒᵖ V} : .ofReal (ex U W) = Rk U W :=
  ENNReal.ofReal_toReal (ne_top_of_le_ne_top h.1 (Rk.mono le_top bot_le))

variable (deg : ∀ i, (z i).1 ∈ 𝒜 e) (no : 𝔸.NoZero (.range fun i => (z i).1))

include deg no in
theorem exact_of_inverts {i} (inv : Inverts 𝔸.h (𝔸.x i) M) : (Whole.diff M z e a).ker ≤ (Whole.diff M z e a).range := fun v zero => by
  have each a b h : Function.Bijective (M.act a b (𝔸.x i)) := (ConcreteCategory.isIso_iff_bijective _).1 (inv a b h)
  have one : Function.Bijective fun t : Whole M => 𝔸.x i • t := by
    refine ⟨fun u v h => funext fun a => (each a _ (add_comm ..)).1 ((Whole.row_smul (𝔸.mem i) rfl u).symm.trans ((congrArg _ h).trans (Whole.row_smul (𝔸.mem i) rfl v))), fun v => ?_⟩
    choose u h using fun a => (each a _ (add_comm ..)).2 (v _)
    exact ⟨u, funext ((add_right_surjective 𝔸.h).forall.2 fun a => (Whole.row_smul (𝔸.mem i) rfl u).trans (h a))⟩
  obtain ⟨n, mem⟩ := no i
  obtain ⟨w, sum⟩ := Ideal.mem_span_range_iff_exists_fun.1 mem
  replace one := smul_iterate (α := Whole M) (𝔸.x i) n ▸ one.iterate n
  have comm (b : B) (u : _ → Whole M) : Koszul.d z (b • u) = b • Koszul.d z u := funext fun T => .trans (Finset.sum_congr rfl fun j _ =>
    (congrArg _ (smul_comm (z j) b (u (T.erase j)))).trans (smul_comm _ b _)) (Finset.smul_sum ..).symm
  let u T := Whole.of M _ (v T)
  have kill j : Koszul.d z (Koszul.contract j u) = (z j).1 • u := funext fun T => by
    have := Koszul.d_contract z j u T
    rw [Whole.d_of deg, show Whole.diff M z e a v = 0 from zero] at this
    exact (add_eq_left.2 (by simp [Koszul.contract])).symm.trans this
  obtain ⟨t, (eq : 𝔸.x i ^ n • t = _)⟩ := one.2.comp_left (∑ j, w j • Koszul.contract j u)
  have key : Koszul.d z t = u := one.1.comp_left (show 𝔸.x i ^ n • Koszul.d z t = 𝔸.x i ^ n • u by rw [← comm, eq, ← sum]; simp only [map_sum, comm, kill, Finset.sum_smul, mul_smul])
  exact ⟨fun T => Whole.row M _ (t T), funext fun T => by rw [← Whole.row_d deg, key, Whole.row_of]⟩

include deg no in
variable (Q a) in
theorem exists_cech : ∃ (C : GradedComplex 𝒜 Kᵐᵒᵖ) (u : C.homology 0 ⟶ rowsOf Q), (∀ j, (Whole.diff (C.X j) z e a).ker ≤ (Whole.diff (C.X j) z e a).range) ∧
    ∀ b, Rk ⊤ (u.app b).hom.range = 0 ∧ Rk (u.app b).hom.ker ⊥ = 0 ∧ ∑' j, (if j = 0 then 0 else Rk (⊤ : Submodule Kᵐᵒᵖ ((C.homology j).obj b)) ⊥) = .ofReal (irreg Q b) := by
  obtain ⟨C, i, sat, exact⟩ : ∃ (C : _) (_ : Q.obj ≅ (𝔸.Q Kᵐᵒᵖ).obj C), (∀ a, 𝔸.Saturated C a) ∧ ∀ j, (Whole.diff (C.X j) z e a).ker ≤ (Whole.diff (C.X j) z e a).range := by
    refine ⟨_, Q.obj.complexIso ≪≫ asIso ((𝔸.Q _).map ((𝔸.toCech _).app Q.obj.cx)), 𝔸.saturated_cech _, fun j v zero => ?_⟩
    obtain ⟨ι, _, N, p, s, sum, inv⟩ := 𝔸.exists_charts Q.obj.cx j
    rw [show v = ∑ l, onChains (s l) e a (onChains (p l) e a v) from funext fun T => by
      have := congr(($(((GrMod.eval 𝒜 _ (a + #T • e)).map_sum _ _).symm.trans (congrArg _ sum))).hom (v T))
      rw [ModuleCat.hom_sum, LinearMap.sum_apply] at this; rw [Finset.sum_apply]; exact this.symm]
    refine Submodule.sum_mem _ fun l _ => ?_
    obtain ⟨w, eq⟩ := exact_of_inverts deg no (inv l).choose_spec (x := onChains (p l) e a v) ((onChains_diff ..).symm.trans ((congrArg _ zero).trans (map_zero _)))
    exact ⟨_, (onChains_diff ..).symm.trans (congrArg _ eq)⟩
  have size j b : Rk (⊤ : Submodule Kᵐᵒᵖ ((C.homology j).obj b)) ⊥ = .ofReal (RamanujanBound.len ((coh j Q).obj b)) := by
    have k : (C.homology j).map (toQuot _) ≅ (coh j Q).map (GenericFibreTheory.Rational.isFinite _).ι := rowsIso sat j ≪≫ (Rate.Roof.Rows 𝔸 _ j).mapIso i.symm
    exact (serreQuotientLength_congr ((GrMod.eval 𝒜 _ b).mapIso k)).trans (Rate.Roof.ofReal_len _).symm
  have k : (C.homology 0).map (toQuot _) ≅ (coh 0 Q).map (GenericFibreTheory.Rational.isFinite _).ι := rowsIso sat 0 ≪≫ (Rate.Roof.Rows 𝔸 _ 0).mapIso i.symm
  refine ⟨C, Transport.Frame.liftToModuleHom k.hom, exact, fun b => ?_⟩
  have iso : IsIso (k.hom.app b) := (GrMod.eval 𝒜 _ b).map_isIso k.hom
  have full := Transport.Frame.length_cokernel_add_erank ((Transport.Frame.liftToModuleHom k.hom).app b)
  rw [Transport.Frame.null_liftToModuleHom, zero_add] at full
  generalize (Transport.Frame.liftToModuleHom k.hom).app b = f at full
  have : Finite' K ((C.homology 0).obj b) := ⟨(size 0 b).trans_ne ENNReal.ofReal_ne_top⟩
  replace full : dm f.hom.range = dm (⊤ : Submodule Kᵐᵒᵖ ((rowsOf Q).obj b)) := (length_top_subtype _).symm.trans (congrArg ENNReal.toReal full)
  have same : dm (⊤ : Submodule Kᵐᵒᵖ ((C.homology 0).obj b)) = dm (⊤ : Submodule Kᵐᵒᵖ ((rowsOf Q).obj b)) :=
    congrArg ENNReal.toReal ((size 0 b).trans (Transport.Frame.length_gradedPoints_obj ..).symm)
  refine ⟨ofReal_ex.symm.trans (ENNReal.ofReal_eq_zero.2 ((ex_of_le le_top).trans_le (sub_nonpos.2 full.ge))),
    ofReal_ex.symm.trans (ENNReal.ofReal_eq_zero.2 (show dm f.hom.ker ≤ 0 by linarith only [dim_range_eq_sub_dim_ker f.hom, full, same])), ?_⟩
  have sum := Transport.Frame.hasSum_irreg Q b
  rw [← sum.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun _ => by split_ifs <;> simp) sum.summable]; simp only [size, apply_ite ENNReal.ofReal, ENNReal.ofReal_zero]

variable [HasLengths M] {A Z : GradedSubmodules M}

include deg in
theorem closed_le : letI D := Whole.diff M z e a; ex ((chains e Z 0 a).comap D) (chains e Z 0 a ⊔ D.range) ≤ submoduleKoszulLength z e Z a + submoduleKoszulLength z e (⊤ : GradedSubmodules M) a := by
  rw [← tail_zero deg, ← tail_zero deg]
  refine (ex_triangle _ (chains e Z 0 a ⊔ (Whole.diff M z e a).ker) _).trans (add_le_add ?_ ?_)
  · rw [← comap_map_eq, ← ex_map]; exact ex_mono (map_le_iff_le_comap.2 fun v m => ⟨m, diff_twice deg v⟩) le_rfl
  exact ENNReal.toReal_mono (ofReal_ex.symm.trans_ne ENNReal.ofReal_ne_top) ((Rk.sup_sup ..).trans (add_le_of_nonpos_of_le (Rk.self ..).le
    (Rk.mono (fun _ m => ⟨mem_chains.2 fun _ => ⟨trivial, nofun⟩, m⟩) LinearMap.map_le_range)))

include deg in
theorem defect_le_sum_homAt : .ofReal (submoduleKoszulLength z e (⊤ : GradedSubmodules M) a) ≤ ∑ p : Fin (k + 1), homAt z a e M p := by
  rw [← tail_zero deg, tail, ofReal_ex]
  refine (Rk.mono_left fun v m => ?_).trans ((Rk.iSup_le_sum ..).trans (sum_le_sum fun _ _ => Rk.anti_right (map_mono fun _ _ => mem_chains.2 fun _ => ⟨trivial, nofun⟩)))
  rw [show v = ∑ p : Fin (k + 1), only p v from funext fun T => by
    rw [Finset.sum_apply, Fintype.sum_eq_single (f := fun p : Fin (k + 1) => only p v T) (⟨#T, (card_finset_fin_le T).trans_lt k.lt_succ_self⟩ : Fin _) fun p n => ite_eq_right fun h => n (Fin.ext (by dsimp only; omega))]
    exact (ite_eq_left rfl).symm]
  exact Submodule.sum_mem _ fun p _ => mem_iSup_of_mem p ⟨only_mem v, (diff_only v).trans (by rw [show Whole.diff M z e a v = 0 from m.2]; exact funext fun _ => ite_self _)⟩

variable (pos : 0 ≤ δ) (many : 2 ^ k ≤ n)

include pos many

theorem sum_sets {f : Finset (Fin k) → ℝ} (h : ∀ T, f T ≤ δ) : ∑ T, f T ≤ n * δ :=
  (sum_le_card_nsmul _ _ _ fun T _ => h T).trans (by simpa using mul_le_mul_of_nonneg_right many pos)

variable (A Z) in
theorem ex_level (p : ℤ) (h : ∀ i ≤ k, i = p → ex (A.1 (a + i • e)) (Z.1 _) ≤ δ) : ex (level k M a e p ⊓ chains e A 0 a) (chains e Z 0 a) ≤ n * δ := by
  rw [chains_zero, chains_zero]
  refine le_trans (ex_mono (U' := .pi .univ fun T : Finset (Fin k) => (if #T = p then ⊤ else ⊥) ⊓ A.1 (a + #T • e)) (fun _ m T t => ⟨m.1 T t, m.2 T t⟩) le_rfl)
    ((ex_pi ..).trans_le (sum_sets pos many fun T => ?_))
  split_ifs with eq; exacts [(ex_mono inf_le_right le_rfl).trans (h _ (card_finset_fin_le T) eq), by simpa [ex_eq]]

theorem submoduleKoszulLength_le_of_close (h : ∀ i ≤ k, ex (A.1 (a + i • e)) (Z.1 _) ≤ δ ∧ ex (Z.1 (a + i • e)) (A.1 _) ≤ δ) : submoduleKoszulLength z e A a ≤ submoduleKoszulLength z e Z a + 2 * (n * δ) := by
  have key {A Z : GradedSubmodules M} (h : ∀ i ≤ k, ex (A.1 (a + i • e)) (Z.1 _) ≤ δ) := abs_le.1 <| (abs_submoduleKoszulLength_sub_le_sum (z := z) (e := e) (le_sup_right (a := A) (b := Z)) a).trans
    (sum_sets pos many fun T => le_of_eq_of_le (by rw [GradedSubmodules.sup_apply, ex_of_le le_sup_right, ← ex_eq']) (h _ (card_finset_fin_le T)))
  linarith only [(key (h · · |>.1)).2, (sup_comm Z A ▸ key (h · · |>.2)).1]

variable (last : s = 0 ∨ s = k)

include deg

variable (A Z) in
theorem first_le (h : ∀ i ≤ k, i ≠ 0 → ex (A.1 (a + i • e)) (Z.1 _) ≤ δ) : ex (A.1 (a + 0 • e)) (Z.1 _) ≤ n * δ + (submoduleKoszulLength z e Z a + submoduleKoszulLength z e (⊤ : GradedSubmodules M) a) := by
  let π := LinearMap.proj (R := Kᵐᵒᵖ) (φ := fun T : Finset (Fin k) => M.obj (a + #T • e)) ∅
  refine (ex_mono (U' := (level k M a e 0 ⊓ chains e A 0 a).map π) (fun v m => ?_) le_rfl).trans ((ex_map π ..).trans_le (le_trans (ex_mono le_rfl (sup_le ?_ ?_))
    ((ex_triangle ..).trans (add_le_add ((ex_map ..).ge.trans ((ex_mono ?_ le_rfl).trans (ex_level A Z pos many 1 fun i l _ => h i l (by omega)))) (closed_le deg)))))
  · refine ⟨Pi.single ∅ v, ⟨mem_level.2 fun T n => Pi.single_eq_of_ne (by simpa using n) _, mem_chains.2 fun T => ⟨?_, nofun⟩⟩,
      Pi.single_eq_same (M := fun T : Finset (Fin k) => M.obj (a + #T • e)) ∅ v⟩
    obtain rfl | n := eq_or_ne T ∅
    exacts [by rwa [Pi.single_eq_same], by rw [Pi.single_eq_of_ne n]; exact zero_mem _]
  · exact fun _ m => (mem_chains.1 m ∅).1
  · rintro _ ⟨v, rfl⟩; rw [mem_comap, show π _ = 0 from (Whole.diff_apply v ∅).trans sum_empty]; exact zero_mem _
  exact map_le_iff_le_comap.2 fun v m => ⟨diff_level (zero_add 1) v m.1, chains_le (diff_mem m.2)⟩

variable (A Z) in
theorem last_le (h : ∀ i ≤ k, i ≠ k → ex (A.1 (a + i • e)) (Z.1 _) ≤ δ) : ex (A.1 (a + k • e)) (Z.1 _) ≤ submoduleKoszulLength z e A a + n * δ :=
  (top_le deg A a _).trans (add_le_add le_rfl ((sum_le_card_nsmul _ _ δ fun j _ => (ex_mono le_rfl fun _ m => GradedSubmodules.act_mem Z m ..).trans (h _ (k.sub_le 1) (by have := j.2; omega))).trans
    (by simpa using mul_le_mul_of_nonneg_right (le_trans (mod_cast k.lt_two_pow_self.le : (k : ℝ) ≤ 2 ^ k) many) pos)))

variable {p : M ⟶ rowsOf Q}

omit pos many deg in
theorem Agrees.parts {Z} (h : Agrees p a Z δ) : irreg Q a ≤ δ ∧ ex ((⊤ : GradedSubmodules (rowsOf Q)).1 a) ((GradedSubmodules.map p ⊤).1 a) ≤ δ :=
  ⟨le_of_add_le_of_nonneg_left h.1 (ex_nonneg ..), by rw [map_apply, GradedSubmodules.top_apply, GradedSubmodules.top_apply, Submodule.map_top]; exact le_of_add_le_of_nonneg_right h.1 (irreg_nonneg ..)⟩

omit pos many deg in
theorem Agrees.mono {Z ε} (h : Agrees p a Z δ) (l : δ ≤ ε) : Agrees p a Z ε := ⟨h.1.trans l, h.2.trans l, h.3.trans l⟩

variable (reg : submoduleKoszulLength z e Z a ≤ δ ∧ submoduleKoszulLength z e (⊤ : GradedSubmodules M) a ≤ δ) (known : ∀ i ≤ k, i ≠ s → Agrees p (a + i • e) (Z.1 _) δ)

include reg known in
theorem homAt_rows {q : ℤ} (far : q ≠ s ∧ q + 1 ≠ s) : homAt z a e (rowsOf Q) q ≤ .ofReal (n * δ + (n * δ + (δ + δ + n * δ))) := by
  refine ofReal_ex.ge.trans (ENNReal.ofReal_le_ofReal ?_)
  let f := onChains (k := k) p e a; let D := Whole.diff M z e a
  have via {V} [AddCommGroup V] [Module Kᵐᵒᵖ V] [Finite' K V] (Y) {U T : Submodule Kᵐᵒᵖ V} : ex U T ≤ ex U Y + ex (U ⊓ Y) T :=
    (ex_triangle U (U ⊓ Y) T).trans_eq (by rw [ex_of_le inf_le_left, ← ex_eq])
  have ker : chains e (pre p ⊥) 0 a = f.ker := Submodule.ext fun _ => mem_chains.trans (.trans (forall_congr' fun _ => and_iff_left nofun) funext_iff.symm)
  refine (via _).trans (add_le_add ((ex_mono (inf_le_inf_left _ fun _ _ => (mem_chains (Z := ⊤) (p := 0)).2 fun _ => ⟨trivial, nofun⟩) le_rfl).trans
    (ex_level ⊤ (GradedSubmodules.map p ⊤) pos many q fun i l _ => (known i l (by omega)).parts.2)) ((ex_mono (U' := (level k M a e q ⊓ f.ker.comap D).map f) (fun v m => ?_) le_rfl).trans ?_))
  · obtain ⟨w, -, eq⟩ := (chains_map p).le m.2
    obtain ⟨u, o, rfl⟩ := (map_level p).ge ⟨m.1.1, fun T _ => ⟨w T, congrFun eq T⟩⟩
    exact ⟨u, ⟨o, (onChains_diff p u).trans m.1.2⟩, rfl⟩
  refine (ex_map ..).trans_le ((via ((chains e Z 0 a).comap D)).trans (add_le_add ((ex_map ..).ge.trans ((ex_mono (by exact map_le_iff_le_comap.2 fun v m => ⟨diff_level rfl v m.1, ker.ge m.2⟩) le_rfl).trans
    (ex_level (pre p ⊥) Z pos many (q + 1) fun i l _ => (known i l (by omega)).high))) ((via _).trans (add_le_add ((ex_mono inf_le_right le_rfl).trans ((closed_le deg).trans (add_le_add reg.1 reg.2)))
      (le_trans ?_ (ex_level Z (pre p ⊥) pos many q fun i l _ => (known i l (by omega)).low))))))
  refine ENNReal.toReal_mono (ofReal_ex.symm.trans_ne ENNReal.ofReal_ne_top) ((Rk.mono_left fun v m => ?_).trans ((Rk.sup_self ..).trans_le (Rk.anti_right (ker.trans_le (LinearMap.ker_le_comap f)))))
  obtain ⟨u, o, _, ⟨w, rfl⟩, sum⟩ := mem_sup.1 m.2
  refine mem_sup.2 ⟨only q u, ⟨only_mem u, mem_chains.2 fun T => ⟨ite_mem.2 ⟨fun _ => (mem_chains.1 o T).1, fun _ => zero_mem _⟩, nofun⟩⟩, D (only (q - 1) w),
    ⟨_, ((map_level p).le ⟨_, only_mem w, rfl⟩).1, (onChains_diff ..).symm⟩, funext fun T => ?_⟩
  rw [diff_only, sub_add_cancel, Pi.add_apply, only, only]
  split_ifs with h; exacts [congrFun sum T, (add_zero _).trans (mem_level.1 m.1.1.1 T h).symm]

include no last reg known in
theorem irreg_end : irreg Q (a + s • e) ≤ 14 * n ^ 3 * δ ∧ submoduleKoszulLength z e (⊤ : GradedSubmodules (rowsOf Q)) a ≤ 14 * n ^ 3 * δ := by
  obtain ⟨C, u, exact, rows⟩ := exists_cech Q a deg no
  have less : (k + 1 : ℕ) ≤ n := le_trans (mod_cast k.lt_two_pow_self) many
  have one : 1 ≤ n := le_trans (by simp) less
  have split p : ∑' j, homAt z a e (C.homology j) p = homAt z a e (rowsOf Q) p + ∑' j, if j = 0 then 0 else homAt z a e (C.homology j) p := by
    rw [← imAt_of_onto u (rows · |>.1), imAt_of_into deg u (rows · |>.2.1)]; convert ENNReal.tsum_eq_add_tsum_ite (0 : ℤ)
  have size (p : ℤ) : ∑' j, (if j = 0 then 0 else Rk (level k (C.homology j) a e p) ⊥) = .ofReal (∑ T : Finset (Fin k) with #T = p, irreg Q (a + #T • e)) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => irreg_nonneg .., ← sum_congr rfl fun _ _ => (rows _).2.2, ← Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
    exact tsum_congr fun j => by rw [size_level, ← sum_filter]; split_ifs <;> simp
  have rest (p : ℤ) (ne : p ≠ s) := (size p).trans_le (ENNReal.ofReal_le_ofReal ((sum_filter ..).trans_le (sum_sets pos many fun T => by
    split_ifs; exacts [(known _ (card_finset_fin_le T) (by omega)).parts.1, pos])))
  have all p : ∑' j, homAt z a e (C.homology j) p ≤ .ofReal (12 * n ^ 2 * δ) := by
    refine (tsum_homAt_le deg C exact (s := s) (c := .ofReal (6 * (n * δ))) (by omega) (fun p far => ?_) p).trans ?_
    · refine (split p).trans_le ((add_le_add (homAt_rows deg pos many reg known (by omega)) (le_trans (ENNReal.tsum_le_tsum fun j => by split_ifs; exacts [le_rfl, homAt_le]) (rest p (by omega)))).trans ?_)
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; exact ENNReal.ofReal_le_ofReal (by linarith only [le_mul_of_one_le_left pos one])
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by grw [less]; exact le_of_eq (by ring))
  simp only [split] at all
  constructor <;> refine (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 ?_
  · obtain ⟨T, -, rfl⟩ := exists_subset_card_eq (s := (univ : Finset (Fin k))) (n := s) (by rw [card_fin]; omega)
    have key := add_le_add (rest (#T + 1) (by omega)) (add_le_add (le_add_self.trans (all #T)) (rest (#T - 1) (by omega)))
    rw [← ENNReal.tsum_add, ← ENNReal.tsum_add, ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)] at key
    refine (ENNReal.ofReal_le_ofReal (single_le_sum (f := fun T : Finset _ => irreg Q (a + #T • e)) (fun _ _ => irreg_nonneg ..) (by simp))).trans ((size #T).ge.trans
      (le_trans (ENNReal.tsum_le_tsum fun j => by split_ifs; exacts [bot_le, level_le z]) (key.trans (ENNReal.ofReal_le_ofReal ?_))))
    linarith only [mul_le_mul_of_nonneg_right (le_self_pow₀ one three_ne_zero) pos, mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one (Nat.le_succ 2)) pos]
  refine (defect_le_sum_homAt deg).trans ((sum_le_card_nsmul _ _ _ fun p _ => le_self_add.trans (all _)).trans ?_)
  rw [← ENNReal.ofReal_nsmul, card_fin, nsmul_eq_mul]; exact ENNReal.ofReal_le_ofReal (by grw [less]; linarith only [show 0 ≤ n ^ 3 * δ by positivity])

include no last reg known in
theorem agrees_end : Agrees p (a + s • e) (Z.1 _) (126 * n ^ 4 * δ) := by
  obtain ⟨first, whole⟩ := irreg_end deg no pos many last reg known
  have one : 1 ≤ n := (one_le_pow₀ one_le_two).trans many
  have small : 14 * (n * δ) ≤ 14 * n ^ 3 * δ := by grw [← le_self_pow₀ one three_ne_zero, mul_assoc]
  rw [show 126 * n ^ 4 * δ = 9 * (n * (14 * n ^ 3 * δ)) by ring]
  generalize 14 * n ^ 3 * δ = x at first whole small
  have l₁ := le_mul_of_one_le_left pos one; have x0 : 0 ≤ x := by linarith only [l₁, small, pos]
  have l₂ := le_mul_of_one_le_left x0 one; have l₃ : δ ≤ 2 * x := by linarith only [l₁, small, pos]
  obtain ⟨-, back, forth⟩ := submoduleKoszulLength_map_two_of_three deg p ⊤ a
  rw [top_inf_eq] at back forth
  suffices ex ((⊤ : GradedSubmodules (rowsOf Q)).1 (a + s • e)) ((GradedSubmodules.map p ⊤).1 _) ≤ 8 * (n * x) ∧ ex (Z.1 (a + s • e)) ((pre p ⊥).1 _) ≤ 9 * (n * x) ∧ ex ((pre p ⊥).1 (a + s • e)) (Z.1 _) ≤ 9 * (n * x) by
    rw [map_apply, GradedSubmodules.top_apply, GradedSubmodules.top_apply, Submodule.map_top] at this
    exact ⟨(add_le_add first this.1).trans (by linarith only [l₂]), this.2.1, this.2.2⟩
  obtain rfl | rfl := last
  · have high := (first_le deg (pre p ⊥) Z pos many (known · · · |>.high)).trans (show _ ≤ 2 * x by linarith only [reg.1, reg.2, l₁, small, pos])
    have eq b : ex ((GradedSubmodules.map p Z).1 b) ((⊥ : GradedSubmodules (rowsOf Q)).1 b) = ex (Z.1 b) ((pre p ⊥).1 b) := by rw [map_apply, ex_map]; rfl
    have low := (eq _).ge.trans ((first_le deg (GradedSubmodules.map p Z) ⊥ pos many fun i l n => (eq _).trans_le (known i l n).low).trans (show _ ≤ 2 * x by rw [submoduleKoszulLength_bot]; linarith only [whole, small, x0]))
    have near := submoduleKoszulLength_le_of_close (z := z) (A := pre p ⊥) (Z := Z) (pos.trans l₃) many fun i l => (eq_or_ne i 0).elim (by rintro rfl; exact ⟨high, low⟩) fun n => ⟨(known i l n).3.trans l₃, (known i l n).2.trans l₃⟩
    exact ⟨(first_le deg ⊤ _ pos many (known · · · |>.parts.2)).trans (by linarith only [near, forth, reg.1, reg.2, whole, small, l₁, l₂, pos]),
      by linarith only [low, l₂, x0], by linarith only [high, l₂, x0]⟩
  have low := (last_le deg Z (pre p ⊥) pos many (known · · · |>.low)).trans (show _ ≤ 2 * x by linarith only [reg.1, l₁, small, pos])
  have onto := (last_le deg ⊤ _ pos many (known · · · |>.parts.2)).trans (show _ ≤ 2 * x by linarith only [whole, small, x0])
  have near := submoduleKoszulLength_le_of_close (z := z) (A := GradedSubmodules.map p ⊤) (Z := ⊤) (pos.trans l₃) many fun i l =>
    ⟨by simpa [ex_eq] using x0, (eq_or_ne i s).elim (· ▸ onto) fun n => (known i l n).parts.2.trans l₃⟩
  exact ⟨by linarith only [onto, l₂, x0], by linarith only [low, l₂, x0],
    (last_le deg (pre p ⊥) Z pos many (known · · · |>.high)).trans (by linarith only [near, back, reg.2, whole, small, l₁, l₂, pos])⟩

include no in
theorem agrees_all {b q : ℕ} {o : ℕ → G} (eq : ∀ i j, o i + j • e = o (i + j)) (fit : 0 < k ∧ b + k ≤ q) (reg : ∀ i, i + k ≤ q → submoduleKoszulLength z e Z (o i) ≤ δ ∧ submoduleKoszulLength z e (⊤ : GradedSubmodules M) (o i) ≤ δ)
    (known : ∀ i < k, Agrees p (o (b + i)) (Z.1 _) δ) {i} (le : i ≤ q) : Agrees p (o i) (Z.1 _) ((126 * n ^ 4) ^ q * δ) := by
  have one : 1 ≤ 126 * n ^ 4 := one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ ((one_le_pow₀ one_le_two).trans many))
  suffices ∀ m, ∀ i ≤ q, b ≤ i + m → i < b + k + m → Agrees p (o i) (Z.1 _) ((126 * n ^ 4) ^ m * δ) from this q i le (by omega) (by omega)
  refine Nat.rec (fun i _ x (y : i < b + k) => by rw [pow_zero, one_mul, ← Nat.add_sub_cancel' (show b ≤ i from x)]; exact known _ (by omega)) fun m ih i l x y => ?_
  have more := le_mul_of_one_le_left pos (one_le_pow₀ (n := m) one)
  rw [pow_succ' _ m, mul_assoc (126 * _)]
  by_cases old : b ≤ i + m ∧ i < b + k + m
  · exact (ih i l old.1 old.2).mono (le_mul_of_one_le_left (pos.trans more) one)
  obtain ⟨j, s, rfl, last⟩ : ∃ j s, j + s = i ∧ (s = 0 ∧ i + m < b ∨ s = k ∧ b + k + m ≤ i) := (lt_or_ge (i + m) b).elim (fun _ => ⟨i, 0, by omega⟩) fun _ => ⟨i - k, k, by omega⟩
  exact eq j s ▸ agrees_end deg no (pos.trans more) many (by omega) ((reg j (by omega)).imp (·.trans more) (·.trans more)) fun t _ _ => eq j t ▸ ih _ (by omega) (by omega) (by omega)

end FormsAsCovers.Summit.Products.Rough.Remote
