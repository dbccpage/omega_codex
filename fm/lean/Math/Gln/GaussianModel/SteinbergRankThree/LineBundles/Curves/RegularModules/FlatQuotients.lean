import Gln.GaussianModel.SteinbergRankThree.LineBundles.Curves.RegularModules.Basic

noncomputable section
namespace SteinbergRankThree.Bundles.Curves
open CategoryTheory Function NefGradedModule
open scoped ENNReal
universe u
variable {M : Weights} {R : Type u} [Ring R] {P Q N T : NefGradedModule M R} {a b c : M.nef} {δ ε : M.Vert}

namespace RegularModule

theorem exists_sub_eq (μ : M.Λ) : ∃ a b : M.nef, b - a = μ := let ⟨a, m, k⟩ := M.exists_nef μ; ⟨⟨a, m⟩, ⟨_, k⟩, by simp⟩

variable (R) in
open Classical in
@[reducible] def discrete : Length R where
  len A := if A = ⊥ then 0 else ⊤
  len_bot := by simp
  len_ker_add_map f A := by
    by_cases h : A.map f = ⊥
    · simp [h, inf_of_le_left (LinearMap.le_ker_iff_map.2 h)]
    · simp [h, show A ≠ ⊥ from fun e => h (by simp [e])]

theorem discrete_eq_zero {V : Type u} [AddCommGroup V] [Module R V] {A : Submodule R V} : (discrete R).len A = 0 ↔ A = ⊥ := by simp [len]

abbrev Strict (P : NefGradedModule M R) : Prop := @Regular M R _ P (discrete R)

theorem strict_iff : Strict P ↔
    ∀ (a μ : M.nef) {n} (s : Fin n → M.S), M.IsNet μ s → LinearMap.ker (P.koszul a μ s) ≤ LinearMap.range (P.koszul a μ s) :=
  forall₅_congr fun _ _ _ _ _ => discrete_eq_zero.trans (by rw [← LinearMap.le_ker_iff_map, Submodule.ker_mkQ])

theorem Strict.eq_zero (p : Strict P) (c : M.nef) {x : P.obj a} (h : ∀ b : M.nef, b - a = c.1 → ∀ s ∈ M.sec c, P.act a b s x = 0) : x = 0 := by
  suffices ∀ μ ∈ M.nef, μ ∈ M.nef ∧ ∀ a x, (∀ b : M.nef, b - a.1 = μ → ∀ s ∈ M.sec μ, P.act a b s x = 0) → x = 0 from (this _ c.2).2 a x h
  refine fun μ m => AddSubmonoid.closure_induction ?_ ⟨zero_mem _, fun a x h => by simpa using h a (by simp) 1 M.one_mem⟩ ?_ (M.nef_le m)
  · refine fun μ ⟨n, s, k⟩ => ⟨M.net_nef k, fun a x h => ?_⟩
    let _ := discrete R
    exact (discrete_eq_zero.1 (Regular.injective (a := a) (b := a + ⟨μ, M.net_nef k⟩) (s := s) p (by simpa))).le
      ((Submodule.mem_iInf _).2 fun i => h _ (by simp) _ (M.net_mem k i))
  · refine fun μ ν _ _ ⟨m, i⟩ ⟨m', j⟩ => ⟨add_mem m m', fun a x h => i a x fun b e s k => j b _ fun c f t l => ?_⟩
    rw [P.act_act (f ▸ l) (e ▸ k), mul_comm]; exact h c (by grind) _ (M.mul_mem k l)

theorem Strict.supported (p : Strict P) (o : 0 ≤ δ) (h : P.Supported δ) : P.Supported M.unit := by
  obtain ⟨n, h⟩ := h
  obtain ⟨m, l⟩ := M.le_unit (n • δ)
  obtain ⟨c, d, f⟩ := exists_sub_eq (M.wt (n • δ))
  refine ⟨m, fun a b e => LinearMap.ext fun x => p.eq_zero c fun b' g s k => ?_⟩
  rw [← P.act_comm (c := a + c) (e ▸ M.one_mem_wt (nsmul_nonneg M.unit_nonneg m)) (by simpa) (Subtype.ext (by push_cast; grind)), ← mul_one 1,
    ← P.act_act (b := a + d) (by convert M.one_mem_wt (sub_nonneg.2 l) using 2; rw [map_sub]; push_cast; grind)
      (by simpa [f] using M.one_mem_wt (nsmul_nonneg o n)), h (a + c) (a + d) (by simpa using f)]
  simp

theorem lower_eq (h : 1 ∈ M.sec (b - a)) (c) : (P.lower a b).obj c = LinearMap.range (P.act (a + c) (b + c) 1) := iSup_pos h

variable [Length R]

theorem regular_quot (p : P.Regular) (h : 1 ∈ M.sec (b - a)) (i : ∀ c, Injective (P.act (a + c) (b + c) 1)) : (P.quot a b).Regular := by
  let u : P.shift a ⟶ P.shift b := ⟨fun c => P.act _ _ 1, fun k => P.act_comm (by simpa) (by simpa using k) (by abel)⟩
  rw [quot, show P.lower a b = u.range from Sub.ext (funext (lower_eq h))]
  exact (p.shift a).coker (p.shift b) u fun c => by simp [u, LinearMap.ker_eq_bot.2 (i c)]

theorem Strict.regular (p : Strict P) : P.Regular := fun a μ _ s h => lenMod_of_le (strict_iff.1 p a μ s h)

variable (P) in
def gap (a b : M.nef) : ℝ≥0∞ := lenMod ⊤ (LinearMap.range (P.act a b 1))

theorem length_quot (h : 1 ∈ M.sec (b - a)) (c) : (P.quot a b).length c = gap P (a + c) (b + c) := by
  rw [gap, ← lower_eq h, lenMod, Submodule.map_top, Submodule.range_mkQ]; rfl

theorem gap_prod : gap (P.prod Q) a b = gap P a b + gap Q a b := by
  simp only [gap, lenMod, Submodule.map_top, Submodule.range_mkQ, ← len_prod, Submodule.prod_top]
  refine len_top_congr ((Submodule.quotEquivOfEq _ _ ?_).trans
    (LinearMap.quotKerEquivOfSurjective (.prodMap (Submodule.mkQ _) (Submodule.mkQ _)) (.prodMap (Submodule.mkQ_surjective _) (Submodule.mkQ_surjective _))))
  simp [LinearMap.ker_prodMap, LinearMap.range_prodMap]

end RegularModule

open RegularModule
variable [Length R]

namespace NefGradedModule.Flat

theorem strict (h : T.Flat) : Strict T := strict_iff.2 h.exact
theorem regular (h : T.Flat) : T.Regular := h.strict.regular

theorem exact_quot (h : T.Flat) (p : 0 ≤ δ) (e : b - a = M.wt δ) (c μ : M.nef) {n} (s : Fin n → M.S) (k : M.IsNet μ s) :
    LinearMap.ker ((T.quot a b).koszul c μ s) ≤ LinearMap.range ((T.quot a b).koszul c μ s) :=
  strict_iff.1 (@regular_quot _ _ _ _ _ _ (discrete R) h.strict (e ▸ M.one_mem_wt p) fun _ => h.injective p (by simpa)) c μ s k

theorem good (h : T.Flat) (p : 0 ≤ δ) (e : b - a = M.wt δ) : (T.quot a b).Good := by
  have o : 1 ∈ M.sec (b - a) := e ▸ M.one_mem_wt p
  have s := strict_iff.2 (h.exact_quot p e)
  refine ⟨s.regular, fun c => ?_, s.supported p ⟨1, fun c d f => LinearMap.ext <| (Submodule.Quotient.mk_surjective _).forall.2 fun x => ?_⟩, h.grows p e⟩
  · have := h.finite (a := a + c) (b := b + c) p (by simpa)
    rwa [length_quot (by simpa), add_zero, add_zero, ← length_quot o] at this
  · rw [one_smul] at f
    rw [Sub.quot_act _ (f ▸ M.one_mem_wt p), LinearMap.zero_apply, Submodule.Quotient.mk_eq_zero, lower_eq o,
      show a + d = b + c from Subtype.ext (by push_cast; grind)]
    exact ⟨x, rfl⟩

theorem shift (h : T.Flat) (c) : (T.shift c).Flat := by
  have l {a b : M.nef} {δ} (p : 0 ≤ δ) (e : b - a = M.wt δ) : ((T.shift c).quot a b).length = ((T.quot a b).shift c).length := funext fun d =>
    (length_quot (e ▸ M.one_mem_wt p) d).trans (.symm <| (length_quot (e ▸ M.one_mem_wt p) _).trans (by rw [add_left_comm, add_left_comm b]; rfl))
  exact ⟨strict_iff.1 (@Regular.shift _ _ _ _ (discrete R) h.strict c), fun p e => h.injective p (by simpa),
    fun p e => l p e ▸ ((h.good p e).shift c).finite 0, fun p e k => by rw [Grows, l p e]; exact ((h.good p e).shift c).grows k⟩

theorem good_of_surjective (q : Q.Flat) (v : Q ⟶ N) (s : ∀ a, Surjective (v.app a)) (r : N.Regular) (k : N.Supported M.unit) : N.Good := by
  have ⟨n, z⟩ := k
  have p := nsmul_nonneg M.unit_nonneg n
  obtain ⟨a, b, e⟩ := exists_sub_eq (M.wt (n • M.unit))
  have o : 1 ∈ M.sec (b - a) := e ▸ M.one_mem_wt p
  obtain ⟨C, l⟩ := r.length_le b
  replace l (c) : N.length c ≤ C * (Q.quot a b).length c := by
    have k : (Q.lower a b).obj c ≤ LinearMap.ker (v.app (b + c)) := by
      rw [lower_eq o]; rintro _ ⟨x, rfl⟩
      rw [LinearMap.mem_ker, v.comm (by simpa), z _ _ (by simpa using e)]; rfl
    have := len_map_le (Submodule.liftQ _ _ k) ⊤
    rw [Submodule.map_top, Submodule.range_liftQ, LinearMap.range_eq_top.2 (s _)] at this
    exact (l c).trans (by gcongr; exact this)
  refine ⟨r, fun c => ne_top_of_le_ne_top (ENNReal.mul_ne_top (by simp) ((q.good p e).finite c)) (l c), k, fun k c μ m => ?_⟩
  obtain ⟨D, h⟩ := q.grows p e k c μ m
  exact ⟨C * D, h.mono fun k h => (l _).trans (by rw [mul_assoc, ENNReal.ofReal_mul C.cast_nonneg, ENNReal.ofReal_natCast]; gcongr)⟩

theorem good_of_exact (p : P.Flat) (q : Q.Flat) {u : P ⟶ Q} {v : Q ⟶ N} (i : ∀ a, Injective (u.app a)) (x : ∀ a, Function.Exact (u.app a) (v.app a))
    (s : ∀ a, Surjective (v.app a)) (o : 0 ≤ δ) (k : N.Supported δ) : N.Good :=
  have r : Strict N := have p := p.strict; have q := q.strict; letI := discrete R; (IsShortExact.of i x s).regular_right p q
  q.good_of_surjective v s r.regular (r.supported o k)

theorem good_coker (p : P.Flat) (q : Q.Flat) (u : P ⟶ Q) (i : ∀ a, Injective (u.app a)) (o : 0 ≤ δ) (k : u.range.quot.Supported δ) :
    u.range.quot.Good := p.good_of_exact q (v := u.range.mkQ) i (fun _ => LinearMap.exact_map_mkQ_range _) (fun _ => Submodule.mkQ_surjective _) o k

end NefGradedModule.Flat
end SteinbergRankThree.Bundles.Curves
