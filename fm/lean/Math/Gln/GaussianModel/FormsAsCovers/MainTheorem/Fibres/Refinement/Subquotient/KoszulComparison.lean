import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.NearlyRegular.KoszulComparison

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Summit.Fibres.Finer.FibreRefinement
open CategoryTheory GaussianFoundations.Laurent QuaternionForms RamanujanBound Finset Submodule Products Products.Rough

variable {G B S K : Type} [AddCommGroup G] {k m n : ℕ} {a e h : G} {β : Budget G} {u : G → ℝ}

def IsForwardStep (β : Budget G) (s : G) : Prop := ∀ n, ∀ a ∈ β.Γ (n + 1), a + s ∈ β.Γ n

namespace IsForwardStep
variable (p : IsForwardStep β e)
include p

theorem once (l : β.BoundedOnLevel n u) : β.BoundedOnLevel (n + 1) fun a => u (a + e) := fun a m =>
  (l _ (p n a m)).trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two n.le_succ) β.nonneg)

theorem le_add_of_le_shift (l : β.BoundedOnLevel n u) : ∀ j : ℕ, β.BoundedOnLevel (n + j) fun a => u (a + j • e)
  | 0 => by simpa
  | j + 1 => by simpa only [succ_nsmul', add_assoc] using p.once (le_add_of_le_shift l j)

theorem sum (l : β.BoundedOnLevel n u) (le : k ≤ m) (s : Finset (Finset (Fin k))) : β.BoundedOnLevel (n + m + m) fun a => ∑ T ∈ s, u (a + #T • e) :=
  .sum (fun T _ => (p.le_add_of_le_shift l #T).mono (by grw [card_finset_fin_le T, le])) (by grw [card_le_univ s, Fintype.card_finset, Fintype.card_fin, le])

end IsForwardStep

variable [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] [OpField K] {M : GrMod 𝒜 (ModuleCat.{0} Kᵐᵒᵖ)} {N : GradedSubmodules M}
  {x : Fin k → Subring.center B}

variable (N) in
def within (h : G) (s : Finset (Finset (Fin k))) : GradedSubmodules (Rough.total k M h) :=
  ⟨fun _ => .pi .univ fun T => (if T ∈ s then N else ⊥).1 _, fun _ _ y _ m T n => GradedSubmodules.act_mem _ (m T n) _ y⟩

theorem mem_within {s v} : v ∈ (within (k := k) N h s).1 a ↔ ∀ T, v T ∈ N.1 _ ∧ (T ∉ s → v T = 0) := forall_congr' fun T => by
  by_cases m : T ∈ s
  · simp [m]
  · simpa +contextual [m] using! (show v T = 0 ↔ v T ∈ N.1 _ ∧ v T = 0 by simp +contextual)

theorem diff_singleton (w j) : Whole.diff M x h a w {j} = M.act _ _ (x j) (w ∅) := by
  rw [Whole.diff_apply, sum_singleton, erase_singleton]; simp [Koszul.sign, filter_singleton]

theorem diff_within {p v} (m : v ∈ (within N h {T | #T < p}).1 a) : Whole.diff M x h a v ∈ (within N h {T | #T < p + 1}).1 a := mem_within.2 fun T => by
  rw [Whole.diff_apply]
  refine ⟨Submodule.sum_mem _ fun _ _ => zsmul_mem (GradedSubmodules.act_mem _ (mem_within.1 m _).1 ..) _, fun l => sum_eq_zero fun i n => ?_⟩
  simp [(mem_within.1 m (T.erase i)).2 (by have := card_erase_add_one n; simp only [mem_filter_univ] at l ⊢; omega)]

theorem act_cycle (deg : ∀ i, (x i).1 ∈ 𝒜 h) {p y v} (m : y ∈ Ideal.span (.range (x · |>.1))) (c : v ∈ (within N h {T | #T < p + 1}).1 a) (z : Whole.diff M x h a v = 0) (b) :
    (Rough.total k M h).act a b y v ∈ (GradedSubmodules.map (diff M x h) (within N h {T | #T < p})).1 b := by
  obtain ⟨u, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.1 m
  change ((Rough.total k M h).act a b _).hom v ∈ _
  rw [map_sum, ModuleCat.hom_sum, LinearMap.sum_apply]
  refine Submodule.sum_mem _ fun i _ => Set.mem_of_eq_of_mem (act_act (deg i) rfl (u i) v).symm (GradedSubmodules.act_mem _ ?_ ..)
  refine ⟨fun T => Whole.row M _ (Koszul.contract i (fun T => Whole.of M _ (v T)) T), mem_within.2 fun T => ?_, funext fun T => ?_⟩
  · by_cases n : i ∈ T
    · simp [Koszul.contract, n]
    have := card_insert_of_notMem n
    obtain ⟨mem, zero⟩ := mem_within.1 c (insert i T)
    rw [show a + h + #T • h = a + #(insert i T) • h by rw [this]; module]
    exact ⟨by simpa [Koszul.contract, n] using zsmul_mem mem _, fun l => by simp [Koszul.contract, zero (by simp only [mem_filter_univ] at l ⊢; omega)]⟩
  have := Koszul.d_contract x i (fun T => Whole.of M _ (v T)) T
  rw [Whole.d_of deg, z] at this
  replace this := (add_eq_left.2 (by simp [Koszul.contract])).symm.trans this
  change Whole.diff M x h (a + h) _ T = M.act _ _ (x i) (v T)
  rw [← Whole.row_d deg, this, Subring.smul_def, Whole.row_smul (deg i) (add_right_comm a (#T • h) h), Whole.row_of]

variable (M) in
def Sees (f : Family 𝒜) (a : G) : Prop := ∀ ⦃b v⦄, a + f.e = b → (∀ j, M.act a b (f.z j) v = 0) → v = 0

variable [HasLengths M]

theorem defect_within_le_sum (f : Family 𝒜) (s : Finset (Finset (Fin k))) (a) : submoduleKoszulLength f.z f.e (within N h s) a ≤ ∑ T ∈ s, submoduleKoszulLength f.z f.e N (a + #T • h) := by
  induction s using Finset.induction with
  | empty => rw [show within (k := k) N h ∅ = ⊥ from eq_bot_iff.2 fun _ _ m => funext fun T => (mem_within.1 m T).2 (notMem_empty _)]; simp
  | insert T s n ih =>
    let π : Rough.total k M h ⟶ M.twist (#T • h) := ⟨fun a => ModuleCat.ofHom (.proj (φ := fun T : Finset (Fin k) => M.obj (a + #T • h)) T), fun _ _ _ => rfl⟩
    have := (submoduleKoszulLength_map_two_of_three f.deg π (within N h (insert T s)) a).1
    rw [show within N h (insert T s) ⊓ pre π ⊥ = within N h s from GradedSubmodules.ext fun a => Submodule.ext fun v =>
        show v ∈ (within N h _).1 a ∧ v T = 0 ↔ _ by
          rw [mem_within, mem_within]
          exact ⟨fun h U => (h.1 U).imp_right fun k m => if e : U = T then e ▸ h.2 else k (by simp [e, m]),
            fun h => ⟨fun U => (h U).imp_right fun k m => k (mt mem_insert_of_mem m), (h T).2 n⟩⟩,
      show GradedSubmodules.map π (within N h (insert T s)) = twist N _ from le_antisymm (fun _ => map_le_iff_le_comap.2 fun _ m => (mem_within.1 m T).1) fun a v m =>
        ⟨Pi.single (M := fun T : Finset (Fin k) => M.obj (a + #T • h)) T v, mem_within.2 fun U => by obtain rfl | e := eq_or_ne U T; exacts [by simpa using! m, by simp [e]],
          Pi.single_eq_same (M := fun T : Finset (Fin k) => M.obj (a + #T • h)) ..⟩, submoduleKoszulLength_twist] at this
    rw [sum_insert n]; linarith

theorem dm_within_eq_sum (s : Finset (Finset (Fin k))) (a) : dm ((within N h s).1 a) = ∑ T ∈ s, dm (N.1 (a + #T • h)) := by
  rw [dm, ← pi_univ_bot, ← sum_ite_mem_eq]
  exact (ex_pi ..).trans (sum_congr rfl fun T _ => by split_ifs; exacts [rfl, Rk.real_eq_zero le_rfl])

theorem Sees.ex_le {f} (sees : Sees M f a) (N : GradedSubmodules M) (V) : ex V (N.1 a) ≤ submoduleKoszulLength f.z f.e N a + ∑ j, ex (V.map (M.act a (a + f.e) (f.z j)).hom) (N.1 _) := by
  refine (ex_triangle _ (⨅ j, (N.1 (a + f.e)).comap (M.act a _ (f.z j)).hom) _).trans ((add_comm ..).trans_le (add_le_add ?_ (by simpa only [ex_map] using ex_iInf_le ..)))
  suffices ∀ b, a + #(∅ : Finset (Fin f.k)) • f.e = b → Sees M f b → ex (⨅ j, (N.1 (a + f.e)).comap (M.act b _ (f.z j)).hom) (N.1 b) ≤ submoduleKoszulLength f.z f.e N a from this a (by simp) sees
  rintro _ rfl sees
  let g := Whole.diff M f.z f.e a ∘ₗ .single Kᵐᵒᵖ (fun T : Finset (Fin f.k) => M.obj (a + #T • f.e)) ∅
  rw [← tail_zero f.deg]
  refine (ex_mono le_rfl (?_ : comap g ((chains f.e N 0 a).map (Whole.diff M f.z f.e a)) ≤ _)).trans ((ex_map ..).ge.trans (ex_mono (map_le_iff_le_comap.2 fun v m => ?_) le_rfl))
  · refine fun v ⟨w, m, e⟩ => sub_eq_zero.1 (sees (b := a + 1 • f.e) (v := w ∅ - v) (by simp) fun j => ?_) ▸ (mem_chains.1 m ∅).1
    have := (diff_singleton w j).symm.trans ((congrFun e {j}).trans (diff_singleton ..))
    rw [LinearMap.single_apply, Pi.single_eq_same] at this
    exact (map_sub ..).trans (sub_eq_zero.2 this)
  refine ⟨mem_chains.2 fun T => ⟨Set.mem_of_eq_of_mem (Whole.diff_apply ..) (Submodule.sum_mem _ fun i l => zsmul_mem ?_ _), by simp⟩, diff_diff f.deg _⟩
  have := card_erase_add_one l
  generalize T.erase i = U at this
  by_cases! h : U ≠ ∅
  · exact (congrArg (M.act _ _ (f.z i) · ∈ N.1 _) (Pi.single_eq_of_ne (M := fun T : Finset (Fin f.k) => M.obj (a + #T • f.e)) h v)).mpr (by simp)
  subst h
  rw [LinearMap.single_apply, Pi.single_eq_same, ← this, show a + (#(∅ : Finset (Fin f.k)) + 1) • f.e = a + f.e by simp]
  exact (mem_iInf _).1 m i

theorem saturate (l : List (Family 𝒜)) (reg : ∀ f ∈ l, f.k ≤ m ∧ IsForwardStep β f.e ∧ β.BoundedOnLevel n (submoduleKoszulLength f.z f.e N) ∧ ∀ a ∈ β.Γ n, Sees M f a) {V}
    (mem : a ∈ β.Γ (n + l.length * (m + 1))) (kill : ∀ y ∈ 𝒜 (l.map (·.e)).sum, ∀ b, a + (l.map (·.e)).sum = b → ∀ v ∈ V, M.act a b y v ∈ N.1 b) :
    ex V (N.1 a) ≤ 2 ^ (n + l.length * (m + 1)) * β.δ := by
  have := β.nonneg
  induction l generalizing a with
  | nil => exact (Rk.real_eq_zero fun v m => by simpa using kill 1 (SetLike.one_mem_graded 𝒜) a (by simp) v m).trans_le (by positivity)
  | cons f l ih =>
    obtain ⟨⟨le, ok, near, sees⟩, reg⟩ := List.forall_mem_cons.1 reg
    rw [List.length_cons, add_one_mul, ← add_assoc] at mem ⊢
    have next (j) := ih (V := V.map (M.act a (a + f.e) (f.z j)).hom) reg (ok _ _ (β.anti (by omega) mem)) <| by
      rintro y d b e _ ⟨v, m, rfl⟩
      exact Set.mem_of_eq_of_mem (act_act (f.deg j) rfl y v) (kill _ (by simpa [add_comm] using SetLike.mul_mem_graded d (f.deg j)) b ((add_assoc ..).symm.trans e) v m)
    replace sees := sees a (β.anti (by omega) mem)
    replace near := near.mono (m := n + l.length * (m + 1)) (by omega) a (β.anti (by omega) mem)
    grw [sees.ex_le N V, near, sum_le_card_nsmul _ _ _ fun j _ => next j, card_fin, nsmul_eq_mul, pow_add _ _ (m + 1),
      ← show (f.k + 1 : ℝ) ≤ 2 ^ (m + 1) from mod_cast (Nat.succ_le_succ le).trans Nat.lt_two_pow_self.le]
    linarith

def koszulPassCostBound (m l : ℕ) : ℕ := m + m + (m + 2) * (l * (m + 1) + 3 * m + 5)

set_option maxHeartbeats 800000 in
theorem pass (deg : ∀ i, (x i).1 ∈ 𝒜 h) (few : k ≤ m) (ok : IsForwardStep β h) (l : List (Family 𝒜))
    (reg : ∀ f ∈ l, f.k ≤ m ∧ IsForwardStep β f.e ∧ β.BoundedOnLevel n (submoduleKoszulLength f.z f.e N) ∧ ∀ a ∈ β.Γ n, Sees M f a) {g} (mem : g ∈ l) (go : IsForwardStep β e)
    (flat : β.BoundedOnLevel n fun b => dm (N.1 (b + e)) - dm (N.1 (b + g.e))) (t : ∀ a b, M.obj a →ₗ[Kᵐᵒᵖ] M.obj b)
    (inj : ∀ b ∈ β.Γ 0, ∀ a a', b + g.e = a → b + e = a' → Function.Injective (t a a'))
    (kill : ∀ y ∈ 𝒜 (l.map (·.e)).sum, ∃ s ∈ Ideal.span (.range (x · |>.1)), ∀ b ∈ β.Γ 0, ∀ a a' c, b + g.e = a → b + e = a' → a' + (l.map (·.e)).sum = c →
      ∀ v, M.act a' c y (t a a' v) = M.act a c s v) : β.BoundedOnLevel (n + koszulPassCostBound m l.length) (submoduleKoszulLength x h N) := by
  let E (p : ℕ) := within (k := k) N h {T | #T < p}
  let Z (p : ℕ) := E p ⊓ pre (diff M x h) ⊥
  let D (p : ℕ) := GradedSubmodules.map (diff M x h) (E p)
  have sub (p) : D p ≤ Z (p + 1) := by rintro a _ ⟨v, m, rfl⟩; exact ⟨diff_within m, diff_diff deg v⟩
  have split (p a) : dm ((D p).1 a) = ∑ T : Finset (Fin k) with #T < p, dm (N.1 (a + #T • h)) - dm ((Z p).1 a) := (dim_map_eq_sub_dim_inf_ker ..).trans (congrArg (· - _) (dm_within_eq_sum ..))
  have up {j a} (m : a ∈ β.Γ (j + m)) (T : Finset (Fin k)) : a + #T • h ∈ β.Γ j := by
    replace m := β.anti (add_le_add (le_refl j) ((card_finset_fin_le T).trans few)) m
    generalize #T = i at m
    induction i generalizing a with
    | zero => simpa
    | succ i ih => simpa only [succ_nsmul', add_assoc] using ih (ok _ _ m)
  have sees (f) (i : f ∈ l) (a) (m : a ∈ β.Γ (n + m)) : Sees (Rough.total k M h) f a := fun b v e z =>
    funext fun T => (reg f i).2.2.2 _ (up m T) (show _ = b + #T • h by rw [← e]; abel) fun j => congrFun (z j) T
  obtain ⟨c, hc⟩ : ∃ c, c = l.length * (m + 1) := ⟨_, rfl⟩
  let Good (p j) := (∀ f ∈ l, β.BoundedOnLevel j (submoduleKoszulLength f.z f.e (D p))) ∧ β.BoundedOnLevel j fun b => dm ((Z p).1 (b + g.e)) - dm ((Z p).1 (b + e))
  have step {p j} (big : n + m + m ≤ j) (good : Good p j) : Good (p + 1) (j + (c + 3 * m + 5)) ∧ β.BoundedOnLevel (j + c + m + 3) fun a => ex ((Z (p + 1)).1 a) ((D p).1 a) := by
    have key : β.BoundedOnLevel (j + c + 1) fun b => dm ((Z (p + 1)).1 (b + g.e)) - dm ((D p).1 (b + e)) := fun b i => by
      have low := up (j := 0) (β.anti (by omega) i)
      let τ : (Rough.total k M h).obj (b + g.e) →ₗ[Kᵐᵒᵖ] (Rough.total k M h).obj (b + e) := .piMap fun _ => t _ _
      have := saturate (m := m) (N := D p) l (fun f i => ⟨(reg f i).1, (reg f i).2.1, good.1 f i, fun a o => sees f i a (β.anti (by omega) o)⟩)
        (V := ((Z (p + 1)).1 _).map τ) (hc ▸ go _ _ i) <| by
          rintro y d c eq _ ⟨v, o, rfl⟩
          obtain ⟨s, span, same⟩ := kill y d
          exact Set.mem_of_eq_of_mem (funext fun T => same _ (low T) _ _ _ (add_right_comm ..) (add_right_comm ..) (by rw [← eq]; abel) _) (act_cycle deg span o.1 o.2 c)
      rw [ex_eq, length_map_of_injective (f := τ) (.piMap fun T => inj _ (low T) _ _ (add_right_comm ..) (add_right_comm ..)), ← hc] at this
      exact ((sub_le_sub_left (dim_submodule_mono inf_le_right) _).trans this).trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two (by omega)) β.nonneg)
    have far : β.BoundedOnLevel (j + c + 2) fun b => ex ((Z (p + 1)).1 (b + g.e)) ((D p).1 (b + g.e)) :=
      key.add ((ok.sum flat few {T | #T < p}).add (n := j + 1) good.2 fun _ => le_rfl) fun b => by
        simp only [ex_of_le (sub p _), split, sum_sub_distrib, show ∀ (T : Finset (Fin k)) e, dm (N.1 (b + #T • h + e)) = dm (N.1 (b + e + #T • h)) from
          fun _ _ => by rw [add_right_comm]]
        linarith
    have gap : β.BoundedOnLevel (j + c + m + 3) fun a => ex ((Z (p + 1)).1 a) ((D p).1 a) := fun a i => ((sees g mem a (β.anti (by omega) i)).ex_le (D p) _).trans <|
      (good.1 g mem).add (n := j + c + m + 3) (.sum (s := univ) (k := m) (fun (_ : Fin g.k) _ => far) (by simpa using (reg g mem).1.trans Nat.lt_two_pow_self.le)) (fun _ => le_rfl) (by omega) a i
        |>.trans' (add_le_add le_rfl (sum_le_sum fun _ _ => ex_mono (map_le_iff_le_comap.2 fun _ m => GradedSubmodules.act_mem _ m ..) le_rfl))
    refine ⟨⟨fun f i => ?_, (key.of_le fun b => sub_le_sub_left (dim_submodule_mono (sub p _)) _).mono⟩, gap⟩
    obtain ⟨le, next, near, -⟩ := reg f i
    exact ((ok.sum near few _).of_le (defect_within_le_sum f _)).add ((good.1 f i).add (n := j + c + 3 * m + 4) (u := submoduleKoszulLength f.z f.e (Z (p + 1))) (next.sum gap le univ)
      fun a => sub_le_iff_le_add'.1 (abs_sub_le_iff.1 (abs_submoduleKoszulLength_sub_le_sum (sub p) a)).1) fun a => (submoduleKoszulLength_map_two_of_three f.deg _ _ a).2.2
  have main (p) : Good p (n + m + m + p * (c + 3 * m + 5)) := by
    induction p with
    | succ p ih => simpa only [add_one_mul, add_assoc] using (step (by omega) ih).1
    | zero =>
      have e : E 0 = ⊥ := eq_bot_iff.2 fun _ _ m => funext fun T => (mem_within.1 m T).2 (by simp)
      exact ⟨fun _ _ => .zero (by simp [D, e, (gc _).l_bot]), .zero fun b _ => sub_nonpos.2 ((Rk.real_eq_zero ((inf_le_left.trans e.le : Z 0 ≤ ⊥) _)).trans_le (ex_nonneg ..))⟩
  refine ((step (by omega) (main (m + 1))).2.of_le fun a => ?_).mono (by rw [koszulPassCostBound, ← hc]; linarith [Nat.zero_le m])
  have e {p} (l : m < p) : (E p).1 a = chains h N 0 a := Submodule.ext fun v => mem_within.trans <| .trans (forall_congr' fun T => by
    simp [((card_finset_fin_le T).trans few).trans_lt l]) mem_chains.symm
  rw [← tail_zero deg]; exact ex_mono (inf_le_inf_right _ (e (by omega)).ge) (map_mono (e (by omega)).le)

end FormsAsCovers.Summit.Fibres.Finer.FibreRefinement
