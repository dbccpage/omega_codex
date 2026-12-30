import Gln.GaussianModel.Varieties.Contraction.ThinValues
import Gln.GaussianModel.Varieties.Contraction.IntersectionNumbers.Pairing
import Gln.GaussianModel.Varieties.Contraction.IntersectionNumbers.GenericValues

set_option linter.unusedSectionVars false
set_option maxSynthPendingDepth 5
noncomputable section
namespace GaussianVarieties.Contract
open Filter Module RamanujanBound Function Finset Local.Value
open Jets (rlen kos)

attribute [local irreducible] Local.Value.eval Local.Value.map Local.Mod.tensAct Local.Value.sub Local.Value.part Local.Value.mark

variable {A Λ α : Type} [CommRing A] [IsDomain A] [IsPrincipalIdealRing A] [Algebra A Qbar] {G : Local A} [Ring Λ] [BigLength Λ] {S : Blocks} [Fintype α]
  {X : Variety A} [e : Embedded X S] [Jets.Base X] {C ε δ σ : ℝ}

section
variable {M M' J : Type} [AddCommGroup M] [Module Λ M] [AddCommGroup M'] [Module Λ M'] [Fintype J] [LinearOrder J]

theorem le_far (N : Submodule Λ M) (f : M →ₗ[Λ] M') (N') [FinLen Λ N] [FinLen Λ (N' : Submodule Λ M')] : rlen Λ N' ≤ rlen Λ N + far N f N' := by
  have := rlen_eq_rlen_inf_ker_add_rlen_map N f; have := realLength_mono (inf_le_left (a := N) (b := N'.comap f))
  linarith [far_eq N f N', excess_map_right N f N', lengthExcess_nonneg N' (N.map f), (realLength_nonneg : 0 ≤ rlen Λ ↥(N ⊓ f.ker))]

theorem dfc_le_add_sum_far {N : ℤ → Submodule Λ M} {N' : ℤ → Submodule Λ M'} [∀ g, FinLen Λ (N g)] [∀ g, FinLen Λ (N' g)] {x : J → _} {y : J → End Λ M'} (a : Axes N x fun _ => 1)
    {f : M →ₗ[Λ] M'} (h : ∀ j m, f (x j m) = y j (f m)) (g) :
    koszulHomologyLength₄ N' y (fun _ => 1) g ≤ koszulHomologyLength₄ N x (fun _ => 1) g + ∑ U : Finset J, (far (N (g + #U)) f (N' (g + #U)) + rlen Λ ↥(N (g + #U) ⊓ f.ker)) := by
  have k : (Submodule.pi .univ fun U : Finset J => N (g + #U) ⊓ (N' (g + #U)).comap f).map (kos x) ≤ .pi .univ fun U => N (g + #U) :=
    Submodule.map_le_iff_le_comap.2 fun s m => by simpa using a.kos_mem (g := g) (c := s) fun U u => by simpa using (m U u).1
  have := rlen_eq_rlen_inf_ker_add_rlen_map ((Submodule.pi .univ fun U : Finset J => N (g + #U) ⊓ (N' (g + #U)).comap f).map (kos x)) (f.compLeft _) |>.trans_le <| add_le_add
    (realLength_mono (B := .pi .univ fun U => N (g + #U) ⊓ f.ker) fun s m U u => ⟨k m.1 U u, congrFun m.2 U⟩)
    (realLength_mono (B := (Submodule.pi .univ fun U => N' (g + #U)).map (kos y)) (by
      rintro _ ⟨_, ⟨s, m, rfl⟩, rfl⟩; exact ⟨f ∘ s, fun U u => (m U u).2, by ext; simp [Jets.kos_apply, h]⟩))
  have gap := Fibre.rlen_map_sub_rlen_map_le (kos x) (Submodule.pi_mono (s := .univ) fun U _ => inf_le_left (a := N (g + #U)) (b := (N' (g + #U)).comap f))
  rw [eq_defect (N' := N) (g' := g) (N := N) (by simp), eq_defect (N' := N') (g' := g) (by simp)]
  simp only [defect, realLength_pi, far_eq, sum_add_distrib, sum_sub_distrib, ← mul_sum] at *
  linarith

end

namespace Layout
variable {L : Layout S G} {μ : L.Func X} {z : G.O}

theorem Adds.near {s} (t : L.Adds X μ z s C ε) (C0 : 0 ≤ C) (ε0 : 0 ≤ ε) {M M' : G.Mod Λ _} {N N' f} (h : L.Graded X z M N) (k : L.Graded X z M' N') (hom : M.Hom M' f)
    (small : ∀ a ∈ s, L.degreeDefect X M (N ·) (a : ℕ) ≤ δ ∧ rlen Λ (N a) ≤ σ ∧ ∀ i ≤ S.width + 1, far (N (a + i : ℕ)) f (N' (a + i : ℕ)) ≤ δ ∧ rlen Λ ↥(N (a + i : ℕ) ⊓ f.ker) ≤ δ) :
    |μ M N - μ M' N'| ≤ #s * (C * (4 + 3 * 2 ^ (S.width + 1)) * δ + ε * (3 * σ + δ)) := by
  have := h.fin; have := k.fin
  rw [← sub_add_cancel (_ - _) (μ M (N · ⊓ f.ker)), sub_right_comm, ← nsmul_eq_mul]
  refine (abs_add_le ..).trans ((add_le_add (t.adds h k hom) (t.bounded (h.ker hom))).trans ?_)
  rw [mul_sum, ← sum_add_distrib]
  refine sum_le_card_nsmul _ _ _ fun a m => ?_
  obtain ⟨fl, len, sm⟩ := small a m
  have sm' (U : Finset (Fin (S.width + 1))) := sm #U (by simpa using U.card_le_univ)
  have x : L.degreeDefect X M' (N' ·) a ≤ δ + 2 ^ (S.width + 1) * (δ + δ) := (dfc_le_add_sum_far (N' := (N' ·)) h.axes (fun j => hom.act (L.adm_whole X 1) (.diagonal (L.axis_mem X j))) a).trans
    (add_le_add fl ((sum_le_card_nsmul _ _ _ fun U _ => add_le_add (sm' U).1 (sm' U).2).trans_eq (by simp [-smul_add])))
  have y : L.degreeDefect X M (N · ⊓ f.ker) a ≤ 2 ^ (S.width + 1) * δ := (eq_defect (N' := fun g : ℤ => N g ⊓ f.ker) (g' := a) (by simp)).trans_le <|
    (sub_le_self _ (mul_nonneg two_pos.le realLength_nonneg)).trans ((realLength_pi _).trans_le ((sum_le_card_nsmul _ _ _ fun U _ => (sm' U).2).trans_eq (by simp)))
  have p : far (N a) f (N' a) ≤ δ ∧ rlen Λ ↥(N a ⊓ f.ker) ≤ δ := sm 0 (by simp)
  grw [x, y, fl, le_far (N a) f (N' a), p.1, p.2, len]; exact le_of_eq (by ring)

variable (X) in
theorem eventually_stable (c : ℚ) : ∀ᶠ C : ℝ in atTop, ∀ {G : Local A} (L : Layout S G) {Λ : Type} [Ring Λ] [BigLength Λ] {Q : G.Value Λ} {N} [FinLen Λ (N : Submodule Λ Q)],
    Q.Stable N → FinLen Λ (L.top X Q N c) ∧ rlen Λ (L.top X Q N c) ≤ C * rlen Λ N := have ⟨C, k⟩ := exists_based X c; (eventually_ge_atTop C).mono fun D le G L _ _ _ _ _ _ st => by
  obtain ⟨β, b, l⟩ := k L
  have bd i : |(Fintype.card (β i) / Fintype.card (L.frame.w i) : ℝ)| ≤ D := by grw [abs_of_nonneg (by positivity), div_le_iff₀ (Nat.cast_pos.2 (L.card_pos i)), l, le]
  have t := tendsto_ultra G.filter bd
  exact (b.finLen st t L.card_pos).imp_right (·.trans_le (mul_le_mul_of_nonneg_right (le_of_tendsto' t (le_of_abs_le <| bd ·)) realLength_nonneg))

end Layout

namespace Place
variable (v : Place A) {k w b : ℕ}

theorem exists_layers {Q : v.Value Λ} {N} (f : Q.Fine (v.π ^ k) N) (n) : ∃ (P : ℕ → Submodule Λ Q) (m : ℕ), P 0 = ⊥ ∧ P m = N ∧
    ∀ j, Q.Fine (v.π ^ k) (P j) ∧ P j ≤ P (j + 1) ∧ ∀ x ∈ v.thin n, ∀ q ∈ P (j + 1), Q.op x q ∈ P j := by
  have := v.twoSided n; have := f.fin
  obtain ⟨m, le⟩ := v.pow_le n
  have mem j q : q ∈ N ⊓ ⨅ x ∈ v.thin n ^ j, (Q.op x).ker ↔ q ∈ N ∧ ∀ x ∈ v.thin n ^ (j : ℕ), Q.op x q = 0 := by simp
  refine ⟨fun j => N ⊓ ⨅ x ∈ v.thin n ^ j, (Q.op x).ker, m * k, eq_bot_iff.2 fun q h => by simpa using ((mem ..).1 h).2 1 (by simp [Submodule.pow_zero]),
    inf_eq_left.2 (le_iInf₂ fun x h q m => ?_), fun j => ⟨⟨fun x q h => ?_, fun q m => f.kill q m.1, inferInstance⟩,
      inf_le_inf_left _ (biInf_mono fun _ => (Ideal.pow_le_pow_right j.le_succ ·)), fun x m q h => ?_⟩⟩
  · suffices ∃ y, y * v.π ^ k = x from this.elim fun y e => by simp [← e, f.kill q m, -map_pow]
    clear * - h le this
    induction k generalizing x with
    | zero => simp
    | succ k ih =>
      rw [mul_add_one, Ideal.IsTwoSided.pow_add] at h
      refine Submodule.mul_induction_on h (fun a m b n => ?_) fun _ _ ⟨a, p⟩ ⟨b, q⟩ => ⟨a + b, by rw [add_mul, p, q]⟩
      obtain ⟨⟨a, rfl⟩, b, rfl⟩ := And.intro (ih a m) (Ideal.mem_span_singleton'.1 (le n))
      exact ⟨a * b, by rw [pow_succ, ((v.π_comm b).pow_left k).mul_mul_mul_comm]⟩
  all_goals rw [mem] at h ⊢; refine ⟨f.whole _ _ h.1, fun y k => (LinearMap.congr_fun (Q.op.map_mul y x) q).symm.trans (h.2 _ ?_)⟩
  exacts [Ideal.mul_mem_right _ _ k, Submodule.mul_mem_mul k m]

variable (X) (L : Layout S v.toLocal)

def Tight (U : Problem S v.Coef α) (b n : ℕ) (D : ℕ → ℝ) (δ : ℝ) : Prop := ∀ a < n, ∀ {Λ : Type} [Ring Λ] [BigLength Λ] {Q : v.Value Λ} {N}, Q.Fine v.π N →
  |rlen Λ (L.sol X Q N U (a + b : ℕ)) - D a * rlen Λ N| ≤ δ * rlen Λ N ∧ L.degreeDefect X ((L.sec X Q).pi α) (L.sol X Q N U ·) (a + b : ℕ) ≤ δ * rlen Λ N

variable {X v L} {μ : L.Func X} {U : Problem S v.Coef α} {D : ℕ → ℝ}

theorem graded_sol {z} [Central z] {Q : v.Value Λ} {N} (f : Q.Fine z N) (U : Problem S v.Coef α) : L.Graded X z ((L.sec X Q).pi α) (L.sol X Q N U) :=
  Layout.graded_sol f (fun _ => whole_bot) id U

set_option maxHeartbeats 400000 in
theorem exists_slope (t : L.IsTest X μ (v.π ^ (k + 1)) w C ε) (C0 : 0 ≤ C) (ε0 : 0 ≤ ε) (h : v.NearlyProportionalToLength fun Q N => Layout.Func.twist μ b ((L.sec X Q).pi α) (L.sol X Q N U))
    {n} (tight : v.Tight X L U b n D δ) (le : w + S.width + 2 ≤ n) : ∃ r, ∀ {Λ : Type} [Ring Λ] [BigLength Λ] {Q : v.Value Λ} {N}, Q.Fine (v.π ^ (k + 1)) N →
    (∀ a < n, rlen Λ (L.sol X Q N U (a + b : ℕ)) ≤ (D a + δ) * rlen Λ N) ∧ |Layout.Func.twist μ b ((L.sec X Q).pi α) (L.sol X Q N U) - r * rlen Λ N| ≤
      C * ∑ _a ∈ range (w + 1), δ * rlen Λ N + ∑ a ∈ range (w + S.width + 2), ((C + ε) * ((D a + δ) * rlen Λ N) - C * rlen Λ (L.sol X Q N U (a + b : ℕ))) := by
  refine h.imp @fun r h Λ _ _ Q N f => ?_
  suffices ∀ η > 0, _ ∧ |Layout.Func.twist μ b ((L.sec X Q).pi α) (L.sol X Q N U) - r * rlen Λ N| ≤ _ + η * rlen Λ N from ⟨(this 1 one_pos).1, le_of_forall_pos_le_add fun _ p =>
    have ⟨η, p, l⟩ := exists_pos_mul_lt p (rlen Λ N); (this η p).2.trans (add_le_add le_rfl ((mul_comm ..).trans_le l.le))⟩
  intro η p
  obtain ⟨i, thin⟩ := (h η p).exists
  obtain ⟨P, m, zero, rfl, step⟩ := v.exists_layers f i
  choose fine mono kill using step
  have fin j := (fine j).fin
  have lin j : Q.Linear (Q.quotient (fine j).whole) (P j).mkQ := fun _ _ => rfl
  have dead j x (m : x ∈ v.thin i) : ∀ q ∈ (P (j + 1)).map (P j).mkQ, (Q.quotient (fine j).whole).op x q = 0 :=
    Set.forall_mem_image.2 fun q n => (Submodule.Quotient.mk_eq_zero _).2 (kill j x m q n)
  have layer j : (Q.quotient (fine j).whole).Fine v.π ((P (j + 1)).map (P j).mkQ) :=
    ⟨fun x => Set.forall_mem_image.2 fun q m => ⟨_, (fine _).whole x q m, rfl⟩, dead j _ (v.π_mem i), inferInstance⟩
  have len : ∑ j ∈ range m, rlen Λ ((P (j + 1)).map (P j).mkQ) = rlen Λ (P m) := sum_range_induction _ (fun j => rlen Λ (P j)) (Fibre.realLength_bot zero.le) m fun j _ => by
    rw [rlen_eq_rlen_inf_ker_add_rlen_map (P (j + 1)) (P j).mkQ, Submodule.ker_mkQ, inf_eq_right.2 (mono j)]
  have step j c : L.sol X Q (P j) U c = L.sol X Q (P (j + 1)) U c ⊓ (L.lift α X (Q' := Q.quotient (fine j).whole) (P j).mkQ).ker ∧
      L.sol X Q (P (j + 1)) U c ≤ (L.sol X (Q.quotient (fine j).whole) ((P (j + 1)).map (P j).mkQ) U c).comap (L.lift α X (P j).mkQ) := by
    have k s : Q.map _ _ _ (Q.quotient (fine j).whole) (P j).mkQ s = (0 : L.sec X _) ↔ s ∈ Q.sub _ _ _ (P j) := Tens.ext_iff.trans <| .trans (forall_congr' fun l =>
      (Eq.congr ((lin j).hom.eval l s) (map_zero _)).trans (Submodule.Quotient.mk_eq_zero _)) Local.Value.mem_sub.symm
    exact ⟨le_antisymm (fun s m => ⟨⟨fun a u => ⟨Local.Value.mem_sub.2 fun l => mono j (Local.Value.mem_sub.1 (m.1 a u).1 l), (m.1 a u).2⟩, m.2⟩, funext fun a => (k _).2 (m.1 a trivial).1⟩)
      fun s m => ⟨fun a u => ⟨(k _).1 (congrFun m.2 a), (m.1.1 a u).2⟩, m.1.2⟩,
        fun s m => Submodule.mem_comap.2 <| Layout.lift_mem (L := L) (X := X) (Q := Q) (Q' := Q.quotient (fine j).whole) (m := id) (x := fun _ => ⊥) (x' := fun _ => ⊥) (W := U)
          (lin j) m (fun _ _ (z : _ = _) => (congrArg _ z).trans (map_zero _)) fun _ _ => Submodule.mem_map_of_mem⟩
  have dims a (l : a < n) : ∑ j ∈ range m, rlen Λ (L.sol X (Q.quotient (fine j).whole) ((P (j + 1)).map (P j).mkQ) U (a + b : ℕ)) ≤ (D a + δ) * rlen Λ (P m) := by
    rw [← len, mul_sum]; exact sum_le_sum fun j _ => (sub_le_iff_le_add'.1 (le_of_abs_le (tight a l (layer j)).1)).trans (add_mul ..).ge
  have bot c : L.sol X Q (P 0) U c = ⊥ := eq_bot_iff.2 fun s m => funext fun a => Tens.ext fun l => (zero.le (Local.Value.mem_sub.1 (m.1 a trivial).1 l)).trans (map_zero _).symm
  refine ⟨fun a l => .trans ?_ (dims a l), (abs_sub_le ..).trans (add_le_add ((t.chain (fun j => L.lift α X (Q' := Q.quotient (fine j).whole) (P j).mkQ) m
    (fun j => ⟨(graded_sol (fine j) U).twist b, ((graded_sol (layer j) U).pow k).twist b, L.hom_lift X (lin j).hom⟩) (funext fun _ => bot _) fun j _ _ => step j _).trans ?_) ?_)⟩
  · rw [← sub_zero (rlen ..), ← Fibre.realLength_bot (bot (a + b : ℕ)).le, ← sum_range_sub fun j => rlen Λ (L.sol X Q (P j) U _)]
    refine sum_le_sum fun j _ => ?_
    have := (graded_sol (L := L) (X := X) (fine (j + 1)) U).fin; have := (graded_sol (L := L) (X := X) (layer j) U).fin
    exact sub_le_iff_le_add'.2 ((rlen_eq_rlen_inf_ker_add_rlen_map ..).trans_le (add_le_add (relLength_eq (step j _).1).ge (realLength_mono (Submodule.map_le_iff_le_comap.2 (step j _).2))))
  · refine add_le_add (mul_le_mul_of_nonneg_left (sum_le_sum fun a l => ?_) C0) (sum_le_sum fun a l => ?_) <;> rw [mem_range] at l
    · rw [← len, mul_sum]; exact sum_le_sum fun j _ => (Layout.degreeDefect_shift ..).trans_le (tight a (by omega) (layer j)).2
    · rw [← Nat.cast_add]; exact sub_le_sub_right (mul_le_mul_of_nonneg_left (dims a (by omega)) (add_nonneg C0 ε0)) _
  · rw [← len, mul_sum, mul_sum, ← sum_sub_distrib]; exact (abs_sum_le_sum_abs ..).trans (sum_le_sum fun j _ => thin (layer j) (dead j))

variable (X) in
theorem exists_deep (w : ℕ) (C0 : 0 ≤ C) (σ0 : 0 ≤ σ) : ∃ K, ∀ {v : Place A} {L : Layout S v.toLocal} {μ : L.Func X} {k b δ} {α : Type} [Fintype α] {U : Problem S v.Coef α} {D},
    δ ∈ Set.Icc 0 1 → L.IsTest X μ (v.π ^ (k + 1)) w C δ → (v.NearlyProportionalToLength fun Q N => Layout.Func.twist μ b ((L.sec X Q).pi α) (L.sol X Q N U)) →
    v.Tight X L U b (w + 2 * S.width + 3) D δ → ∀ {Λ : Type} [Ring Λ] [BigLength Λ] {Q : v.Value Λ} {P N f}, Q.Fine (v.π ^ (k + 1)) P → rlen Λ P = 1 →
    L.Graded X (v.π ^ (k + 1)) ((L.sec X Q).pi α) N → ((L.sec X Q).pi α).Hom ((L.sec X Q).pi α) f → (∀ a < w + 2 * S.width + 3, D a ≤ σ ∧ |rlen Λ (N (a + b : ℕ)) - D a| ≤ δ ∧
      L.degreeDefect X _ (N ·) (a + b : ℕ) ≤ δ ∧ rlen Λ ↥(N (a + b : ℕ) ⊓ f.ker) ≤ δ ∧ exc ((N (a + b : ℕ)).map f) (L.sol X Q P U (a + b : ℕ)) ≤ δ) →
    v.Near (K * δ) (Layout.Func.twist μ b _ N) fun Q P => Layout.Func.twist μ b ((L.sec X Q).pi α) (L.sol X Q P U) := by
  let K := C * (w + 1) + (w + S.width + 2 : ℕ) * (4 * C + σ + 1)
  refine ⟨K + (K + (w + S.width + 2 : ℕ) * (C * (4 + 3 * 2 ^ (S.width + 1)) * 5 + (3 * (σ + 1) + 5))),
    @fun v L μ k b δ α _ U D ⟨δ0, δ1⟩ t h tight Λ _ _ Q P N f fine one gr hom small Λ' _ _ Q' P' kill wh fin => ?_⟩
  obtain ⟨r, slope⟩ := exists_slope t C0 δ0 h tight (by omega)
  have near {Λ : Type} [Ring Λ] [BigLength Λ] {Q : v.Value Λ} {P} (f : Q.Fine (v.π ^ (k + 1)) P) (x : ℝ) (x0 : x ≤ 3)
      (l : ∀ a < w + S.width + 2, (D a - x * δ) * rlen Λ P ≤ rlen Λ (L.sol X Q P U (a + b : ℕ))) :
      |Layout.Func.twist μ b ((L.sec X Q).pi α) (L.sol X Q P U) - r * rlen Λ P| ≤ K * δ * rlen Λ P := by
    refine (slope f).2.trans ((add_le_add le_rfl (sum_le_card_nsmul _ _ ((4 * C + σ + 1) * δ * rlen Λ P) fun a m => ?_)).trans_eq (by simp [K]; ring))
    rw [mem_range] at m
    have : 0 ≤ rlen Λ P := realLength_nonneg
    grw [← l a m, x0, ← (small a (by omega)).1, ← δ1]; exact le_of_eq (by ring)
  have := gr.fin; have := (graded_sol (L := L) (X := X) fine U).fin
  have dims a (l : a < w + 2 * S.width + 3) : far (N (a + b : ℕ)) f (L.sol X Q P U (a + b : ℕ)) ≤ 5 * δ ∧ D a - 3 * δ ≤ rlen Λ (L.sol X Q P U (a + b : ℕ)) := by
    obtain ⟨-, x, -, y, z⟩ := small a l
    have up := (slope fine).1 a l
    rw [abs_le] at x; rw [lengthExcess_map_left] at z; rw [one] at up
    constructor <;> linarith [far_eq (N (a + b : ℕ)) f (L.sol X Q P U (a + b : ℕ)), (lengthExcess_nonneg ..).trans_eq (excess_map_right (N (a + b : ℕ)) f (L.sol X Q P U (a + b : ℕ)))]
  have x := near fine 3 le_rfl fun a l => by rw [one, mul_one]; exact (dims a (by omega)).2
  have f' : Q'.Fine v.π P' := ⟨wh, kill, ⟨fin⟩⟩
  have y := near (P := P') ⟨wh, fun q m => by rw [pow_succ, map_mul, End.mul_apply, kill q m, map_zero], ⟨fin⟩⟩ 1 (by simp) fun a l => by
    linarith only [(abs_le.1 (tight a (by omega) f').1).1]
  have z := (((pow_one (v.π ^ (k + 1))).symm ▸ t).adds (k := 0) C0 δ0 |>.twist b).near (δ := 5 * δ) (σ := σ + 1) C0 δ0 gr (graded_sol fine U) hom <| forall_mem_map.2 fun a l => by
    rw [mem_range] at l
    obtain ⟨x, y, z, -⟩ := small a (by omega)
    refine ⟨z.trans (by linarith), (sub_le_iff_le_add'.1 (le_of_abs_le y)).trans (add_le_add x δ1), fun i k => ?_⟩
    rw [addRightEmbedding_apply, add_right_comm]; exact ⟨(dims _ (by omega)).1, (small _ (by omega)).2.2.2.1.trans (by linarith)⟩
  rw [one, mul_one, mul_one, abs_sub_comm] at x; rw [abs_sub_comm, card_map, card_range] at z
  refine (abs_sub_le ..).trans ((add_le_add y le_rfl).trans ?_)
  have : 0 ≤ rlen Λ' P' := realLength_nonneg
  grw [← sub_mul, abs_mul, abs_of_nonneg this, (abs_sub_le ..).trans (add_le_add x z), ← add_mul]
  exact mul_le_mul_of_nonneg_right (by linear_combination (5 * (w + S.width + 2 : ℕ) : ℝ) * mul_le_of_le_one_right δ0 δ1) this

end Place
end GaussianVarieties.Contract
