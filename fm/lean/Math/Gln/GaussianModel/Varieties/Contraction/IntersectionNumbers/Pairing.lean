import Gln.GaussianModel.Varieties.Contraction.IntersectionNumbers.PairingRightAdjoint
import Gln.GaussianModel.Varieties.Contraction.Rounding.Main

set_option linter.unusedSectionVars false
set_option maxSynthPendingDepth 5
noncomputable section
namespace GaussianVarieties.Contract
open Filter RamanujanBound Function Finset Local.Value
open Jets (rlen)
open Finsupp (linearCombination)
open Round (Weight)

attribute [local irreducible] Local.Value.eval Local.Value.map Local.Mod.tensAct Local.Value.sub Local.Value.part

variable {A Λ α : Type} [CommRing A] [IsDomain A] [IsPrincipalIdealRing A] [Algebra A Qbar] {G : Local A} [Ring Λ] [BigLength Λ] {S : Blocks} [Nonempty S.ι] [Fintype α]
  {X : Variety A} [e : Embedded X S] [Jets.Base X] {E : Ord X} {s : S.ι → ℕ} {a d m l : ℕ}

structure IsMean (a : ℕ) (D : List ℕ →₀ ℝ) : Prop where
  words : ∃ l, ∀ w ∈ D.support, w.length = l ∧ ∀ d ∈ w, a ≤ d
  sum : (D.sum fun _ c => c) = 1

theorem Ord.combination_act (f : Ord X → ℝ) (D F) :
    linearCombination ℝ f (act D F) = linearCombination ℝ (fun w => linearCombination ℝ (fun E => f (List.foldr (fun d E => E.omega d) E w)) F) D := by
  simp [act, Finsupp.sum, Finsupp.linearCombination_apply _ D, comp_def]

theorem Ord.Sound.foldr (h : E.Sound s a) {w : List ℕ} (l : ∀ d ∈ w, a ≤ d) : (w.foldr (fun d E => E.omega d) E).Sound s a := fun v k =>
  List.foldr_append .. ▸ h (v ++ w) (List.forall_mem_append.2 ⟨k, l⟩)

theorem Ord.Sound.regular (h : E.Sound s a) : E.Regular s a := (h [] nofun).1
theorem Ord.Sound.bundle (h : E.Sound s a) (x : a ≤ m) (y : a ≤ d) : (E.bundle m d l).Sound s a := E.bundle_eq .. ▸ h.foldr (by grind)

namespace Layout
variable {L : Layout S G} {z : G.O}

theorem rlen_inf_eq_of_excess_nonpos {M : Type} [AddCommGroup M] [Module Λ M] {T T' Z I P : Submodule Λ M} [FinLen Λ T'] (le : T ≤ T') (up : P ≤ T ⊓ Z) (low : T ⊓ I ≤ P) (ex : exc (T' ⊓ Z) I ≤ 0) :
    rlen Λ ↥(T ⊓ Z) = rlen Λ P := by
  have := finLen_of_le le; have := finLen_of_le up
  have := (lengthExcess_mono (inf_le_inf_right Z le) le_rfl).trans ex
  rw [exc_eq_rlen_sub_rlen_inf, sub_nonpos] at this
  exact (this.trans (realLength_mono ((inf_le_inf_right _ inf_le_left).trans low))).antisymm (realLength_mono up)

theorem sheaf_top [Central z] {Q : G.Value Λ} {N} (f : Q.Fine z N) (t : ℤ) : L.Sheaf X z (L.weak X (L.sec X Q) 1) fun g => L.top X Q N (g + t : ℤ) :=
  ⟨fun _ => fine_top f _, fun g n _ _ _ k => maps_top f.whole.stable _ _ (by rwa [add_right_comm _ n, Int.cast_add _ n, between_add])⟩

variable (α) in
theorem graded_top [Central z] {Q : G.Value Λ} {N} (f : Q.Fine z N) : L.Graded X z ((L.sec X Q).pi α) fun c => .pi .univ fun _ => L.top X Q N c := by
  simpa [Local.Value.sol] using graded_sol (L := L) (X := X) f (fun _ => whole_bot) id (∅ : Problem S _ α)

variable (L X) in
def Follows (μ : L.Func X) (z : G.O) (w d : ℕ) (F : Ord X →₀ ℝ) (ε H : ℝ) : Prop := ∀ {Λ α : Type} [Ring Λ] [BigLength Λ] [Fintype α] {Q : G.Value Λ} {N₀ N} (t : ℕ), Q.Fine z N₀ →
  L.Graded X z ((L.sec X Q).pi α) N → (∀ c, N c ≤ .pi .univ fun _ => L.top X Q N₀ c) → |Func.twist μ t _ N - linearCombination ℝ (L.meet X Q (N (d + t : ℕ)) (d + t)) F| ≤
    ε * ∑ i ∈ range (w + S.width + 2), rlen Λ (N (i + t)) + H * ∑ i ∈ range (w + 1), L.degreeDefect X _ (N ·) (i + t : ℕ)

theorem Weighs.sum [L.Divisible] {w} {φ : α → Weight (L.Window X w)} {f : α → _} (c : α → ℝ) (h : ∀ i, Weighs (φ i) (f i)) : Weighs (∑ i, c i • φ i) fun _ _ _ M N => ∑ i, c i * f i M N :=
  fun s p => (_root_.sum_apply ..).trans (sum_congr rfl fun i _ => congrArg (c i * ·) (h i s p))

theorem IsTest.mono {μ : L.Func X} {w C ε η} (t : L.IsTest X μ z w C ε) (l : ε ≤ η) : L.IsTest X μ z w C η :=
  ⟨t.bounded, fun f m h z k => (t.chain f m h z k).trans (by gcongr; exact sum_nonneg fun _ _ => realLength_nonneg)⟩

theorem IsTest.smul {μ : L.Func X} {w C ε} (t : L.IsTest X μ z w C ε) {c : ℝ} (p : 0 ≤ c) : L.IsTest X (fun M N => c * μ M N) z w (c * C) (c * ε) :=
  ⟨fun h => by grw [abs_mul, abs_of_nonneg p, t.bounded h, mul_assoc], fun f m h z k => by
    grw [← mul_sum, ← mul_sub, abs_mul, abs_of_nonneg p, t.chain f m h z k]; simp only [sum_sub_distrib, ← mul_sum]; exact le_of_eq (by ring)⟩

namespace Kernel
variable (X) (tw : ℕ → ℤ) (c : ℕ) (C : ℕ → ℝ)

theorem eventually_plain : ∀ᶠ n : ℕ in atTop, (∀ p ≤ 2, |tw p| ≤ n) ∧ ∀ {G : Local A} {L : Layout S G} (K : L.Kernel X tw c C) {E : Ord X} {s a} (r : E.Regular s a) un {Λ : Type} [Ring Λ]
    [BigLength Λ] {M : G.Mod Λ _} {N z} {g b : ℤ}, L.Sheaf X z M N → (∀ i : ℤ, |i - g| ≤ n → L.degreeDefect X M N i ≤ 0) → a + n ≤ b → (∀ p, FinLen Λ (K.terms M (L.plain r un) N p g b)) ∧
    exc (K.terms M (L.plain r un) N 1 g b ⊓ (K.step M _ 0).ker) ((K.terms M _ N 2 g b).map (K.step M _ 1)) ≤ 0 := by
  refine ((Set.finite_le_nat 2).eventually_all.2 fun p _ => tendsto_natCast_atTop_atTop.eventually_ge_atTop _).and ?_
  filter_upwards [eventually_exact_le X tw c C 0] with n ex G L K E s a r un Λ _ _ M N z g b h fl le
  obtain ⟨H, H0, reg⟩ := ((eventually_ge_atTop 0).and (eventually_near (a := b) (n := n) fun i l => L.regular_plain r un (b := i) (by rw [abs_le] at l; omega))).exists
  have fin p g b : FinLen Λ (K.terms M (L.plain r un) N p g b) := by
    by_cases l : a ≤ b + tw p
    · obtain ⟨_, _, k⟩ := K.exists_len (z := 0) (L.regular_plain r un l).exists.choose_spec; exact (k g h.zero).1
    · have : FinLen Λ (⊥ : Submodule Λ (K.prod M (L.plain r un))) := ⟨by simp⟩
      exact finLen_of_le (B := ⊥) fun s m => Tens.ext fun k => (mem_part.1 m.2 k fun i u f n => by rw [show f = 0 by simpa only [l, if_false] using! n, map_zero]).trans (map_zero _).symm
  exact ⟨fun _ => fin .., (ex K _ h.zero fin fl reg H0).1.trans_eq (by simp)⟩

theorem eventually_pairing : ∀ᶠ n : ℕ in atTop, ∀ {G : Local A} {L : Layout S G} {K : L.Kernel X tw c C} {m l} {E : Ord X} {s a}, K.IsOmega m l → a ≤ m → E.Sound s a →
    (∀ i, ∃ n > 0, L.u i = n • s) → ∀ {Λ α : Type} [Ring Λ] [BigLength Λ] [Fintype α] {M : G.Mod Λ _} {Q : G.Value Λ} (j : M →ₗ[Λ] α → L.sec X Q) {N N' z} {g t : ℤ} {d k : ℕ},
    Injective j → (∀ k x a, j (M.act k x) a = (L.sec X Q).act k (j x a)) → L.Sheaf X z M N → L.Sheaf X z M N' → N ≤ N' → (∀ i : ℤ, |i - g| ≤ n → L.degreeDefect X M N' i ≤ 0) →
    (∀ g, ∀ x ∈ N' g, ∀ a, j x a ∈ Q.part _ _ (L.whole X (g + t) ·)) → a + 2 * n ≤ d → a ≤ k → g + tw 1 + t = k →
    K.pairing M N g d E = L.meet X Q ((N (g + tw 1)).map j) k (E.bundle m d l) := by
  filter_upwards [eventually_plain X tw c C] with n ⟨room, ex⟩ G L K m l E s a om am h un Λ α _ _ _ M Q j N N' z g t d k inj comm sh sh' le fl deg hd hk eq
  have x := abs_le.1 (room 1 (by simp)); have y := abs_le.1 (room 2 le_rfl); have := abs_le.1 (room 0 (by simp))
  obtain ⟨P, up, low, q⟩ := om.exists_between h.regular un j inj (fun _ k _ => comm k) sh sh' le (sub_add_cancel (d : ℤ) _) eq deg (by omega) (by omega)
    (L.splits (h.bundle am (by omega)).regular un (by omega))
  obtain ⟨fin, ex⟩ := ex K h.regular un (b := d - tw 1) sh' fl (by omega)
  rw [K.pairing_eq h.regular un sh (sub_add_cancel ..) (by omega) (by omega), ← q]
  have := fin 1
  exact rlen_inf_eq_of_excess_nonpos (T' := K.terms M (L.plain h.regular un) N' 1 g (d - tw 1))
    (fun s m => ⟨Local.Value.mem_sub.2 fun l => ⟨Local.Value.mem_sub.2 fun k => le _ (Local.Value.mem_sub.1 (Local.Value.mem_sub.1 m.1 l).1 k),
    (Local.Value.mem_sub.1 m.1 l).2⟩, m.2⟩) up low ex

theorem eventually_weighs : ∀ᶠ n : ℕ in atTop, ∀ {G : Local A} {L : Layout S G} [L.Divisible] (K : L.Kernel X tw c C) {F : Ord X →₀ ℝ} {s a}, (∀ E ∈ F.support, E.Sound s a) →
    (∀ i, ∃ n > 0, L.u i = n • s) → ∀ g w d : ℕ, n ≤ g → g + n ≤ w → a + 2 * n ≤ d →
    ∃ φ : Weight (L.Window X w), Round.Graded.Adds φ ∧ Weighs φ fun _ _ _ M N => linearCombination ℝ (K.pairing M N g d) F := by
  filter_upwards [eventually_plain X tw c C] with n ⟨room, ex⟩ G L _ K F s a h un g w d hg hw hd
  suffices ∀ E ∈ F.support, ∃ φ : Weight (L.Window X w), Round.Graded.Adds φ ∧ Weighs φ fun _ _ _ M N => K.pairing M N g d E by
    choose! φ adds k using this
    refine ⟨∑ E ∈ F.support, F E • φ E, fun v v' M N _ _ a b c d => ?_, fun h p => ?_⟩ <;> simp only [_root_.sum_apply, _root_.smul_apply]
    exacts [sum_congr rfl fun E m => congrArg _ (adds E m v v' M N a b c d), sum_congr rfl fun E m => congrArg _ (k E m h p)]
  intro E m
  have r := (h E m).regular
  replace room p l := abs_le.1 (room p l)
  have r₁ := room 1 (by simp); have r₀ := room 0 (by simp); have r₂ := room 2 le_rfl
  obtain ⟨x, -, len⟩ := K.exists_len (z := 0) (b := d - tw 1) (p := 1) (L.regular_plain r un (by omega)).exists.choose_spec
  have mat p (l : p < 2) := have := room p l.le; have := room (p + 1) l
    K.exists_mat (w := w) (L.plain r un) (p := p) (a := g) (b := d - tw 1) (L.isPiece_plain r un (by omega)).1 (L.isPiece_plain r un (by omega)).1 (place_eq (by omega)) (place_eq (by omega))
  obtain ⟨⟨m₀, h₀⟩, m₁, h₁⟩ := And.intro (mat 0 two_pos) (mat 1 one_lt_two)
  obtain ⟨φ, hφ, k⟩ : ∃ φ : Weight (L.Window X w), (∀ ρ, φ ρ = x * ρ (.of (CategoryTheory.CategoryStruct.id ((L.toric X).line _ (place S w (g + tw 1))))) - ρ m₀) ∧
      Weighs φ fun Λ _ _ M N => rlen Λ ↥(K.terms M (L.plain r un) N 1 g (d - tw 1) ⊓ (K.step M _ 0).ker) := by
    refine ⟨x • .proj _ - .proj m₀, fun _ => rfl, fun h p => show x * _ - _ = _ from ?_⟩
    obtain ⟨_, q⟩ := len g h.zero
    exact sub_eq_of_eq_add (((congrArg _ (p.len _)).trans (by rw [place_eq (by omega), ← q])).trans ((rlen_eq_rlen_inf_ker_add_rlen_map ..).trans (congrArg _ (h₀ h p).symm)))
  have other {v : Round.Values} (F : CategoryTheory.Functor (L.Window X w) v.C) [F.Additive] (z : (L.toric X).graded.defect w (Round.ranks F) = 0) : φ (Round.ranks F) = Round.ranks F m₁ := by
    obtain ⟨M, N, -, -, h, -, p⟩ := exists_module F
    obtain ⟨fin, ex⟩ := ex K r un (g := g) (b := d - tw 1) h (fun i l => z ▸ (p.degreeDefect_le_of_presents h i (by rw [abs_le] at l; omega) (by rw [abs_le] at l; omega)).1) (by omega)
    rw [k h p, h₁ h p]
    exact rlen_inf_eq_of_excess_nonpos le_rfl (Submodule.map_le_iff_le_comap.2 fun s m => ⟨K.step_mem M _ h.maps _ _ _ s m, K.step_step ..⟩) inf_le_right ex
  refine ⟨φ, fun v v' M N _ _ a b q l => le_antisymm (by rw [other M a, other N b]; exact l _) ?_, fun h p => (k h p).trans (K.pairing_eq r un h (sub_add_cancel ..) (by omega) (by omega)).symm⟩
  rw [hφ, hφ, Round.ranks_of, Round.ranks_of, M.map_id, N.map_id, rank_id, rank_id, q]; exact sub_le_sub_left (l _) _

set_option maxHeartbeats 800000 in
theorem eventually_mean (am : a ≤ m) (l) : ∀ᶠ g : ℕ in atTop, ∃ d : ℕ, g + tw 1 = d ∧ ∀ᶠ w : ℕ in atTop, ∃ Θ, IsMean a Θ ∧ (∀ v ∈ Θ.support, l ≤ v.length) ∧ ∃ B > 0,
    ∀ {G : Local A} {L : Layout S G} [L.Divisible] {K : L.Kernel X tw c C} (z : G.O) [Central z] {F : Ord X →₀ ℝ} {s}, K.IsOmega m l → (∀ E ∈ F.support, E.Sound s a) →
    (∀ i, ∃ n > 0, L.u i = n • s) → (∀ {Λ : Type} [Ring Λ] [BigLength Λ] {M : G.Mod Λ _} {N}, L.Regular X w z M N → |linearCombination ℝ (K.pairing M N g d) F| ≤ size S w N) →
    ∀ ε > 0, ∃ H, ∀ k : ℕ, ∃ μ : Weight (L.Window X w), L.IsTest X (weigh μ) (z ^ k) w B ε ∧ L.Follows X (weigh μ) (z ^ k) w d (Ord.act Θ F) ε H := by
  obtain ⟨n, pair, weighs, free, room⟩ := ((eventually_pairing X tw c C).and ((eventually_weighs X tw c C).and
    ((tendsto_natCast_atTop_atTop.eventually (eventually_forall_ge_atTop.2 ((eventually_exact X).and (eventually_flaw_pi_top_nonpos X)))).and
      (tendsto_natCast_atTop_atTop.eventually_ge_atTop |tw 1|)))).exists
  rw [abs_le] at room
  filter_upwards [eventually_rounding X tw c C, eventually_ge_atTop (a + 3 * n)] with g round hg
  obtain ⟨d, hd⟩ := Int.eq_ofNat_of_zero_le (a := g + tw 1) (by omega)
  refine ⟨d, hd, ?_⟩
  filter_upwards [round, eventually_ge_atTop (g + n)] with w ⟨κ, pos, B, B0, round⟩ hw
  let word d := List.replicate l m ++ [d]
  obtain ⟨r, hr, r0⟩ : ∃ r, r * ((∑ n, κ n) * ∑ n, κ n) = 1 ∧ 0 < r := ⟨_, inv_mul_cancel₀ (by positivity), by positivity⟩
  let Θ := ∑ p : _ × _, Finsupp.single (word (2 * d + p.2.1) ++ (word (2 * d + p.1.1) ++ word d)) (r * (κ p.1 * κ p.2))
  have sup v (k : v ∈ Θ.support) : v.length = 3 * (l + 1) ∧ ∀ d ∈ v, a ≤ d := by
    obtain ⟨p, -, k⟩ := Finsupp.mem_support_finsetSum _ k
    rw [((Finsupp.mem_support_single ..).1 k).1]; clear * - am hd hg room; grind
  refine ⟨Θ, ⟨⟨_, sup⟩, ?_⟩, fun v k => by have := (sup v k).1; omega, r * B, by positivity, @fun G L _ K z _ F s om h un norm ε ε0 => ?_⟩
  · rw [Finsupp.sum_finsetSum _ _ _ (by simp) (by simp), ← hr, sum_mul_sum]; simp only [Finsupp.sum_single_index, Fintype.sum_prod_type, mul_sum]
  have sound {F : Ord X →₀ ℝ} (h : ∀ E ∈ F.support, E.Sound s a) {k} (x : d ≤ k) : ∀ E ∈ (F.mapDomain (·.bundle m k l)).support, E.Sound s a := fun E n => by
    classical obtain ⟨E, mem, rfl⟩ := mem_image.1 (Finsupp.mapDomain_support n); exact (h E mem).bundle am (by omega)
  have step {F : Ord X →₀ ℝ} (h : ∀ E ∈ F.support, E.Sound s a) {k} (x : d ≤ k) (i : ℕ) {Λ : Type} [Ring Λ] [BigLength Λ] {M : G.Mod Λ _} {N} (sh : L.Sheaf X 0 M N) :
      linearCombination ℝ (K.pairing (K.next M) (fun b => K.smooth M N g (g + i + b)) g k) F = linearCombination ℝ (K.pairing M N g (2 * d + i)) (F.mapDomain (·.bundle m k l)) := by
    have f := K.fine_part (sh.fine (g + tw 1)) 1
    have top := sheaf_top (L := L) (X := X) f (g + i + tw 1)
    rw [Finsupp.linearCombination_mapDomain]
    refine sum_congr rfl fun E n => congrArg (F E * ·) ((pair om am (h E n) un (M := K.next M) (Q := K.value M) (.pi fun _ : Unit => .id) (t := g + i + tw 1) (k := 2 * d + i)
      (fun _ _ => (congrFun · ())) (fun _ _ _ => rfl) (K.sheaf_next sh _ _) top (fun b => inf_le_left.trans (by rw [show g + i + b + tw 1 = b + (g + i + tw 1) by ring]))
      (fun b l => ?_) (fun _ _ m _ => by simpa only [degree_int] using! m.2) (by omega) (by omega) (by omega)).trans (congrArg (L.meet X _ · _ _) ?_))
    · have := fun g => (top.fine g).fin
      refine (top.axes.dfc_eq_zero_of_koszul_exact ?_).le
      simpa only [add_right_comm b (#_ : ℤ)] using! (free (b + (g + i + tw 1)) (by rw [abs_le] at l; omega)).1 L _ _ f.whole.stable
    · rw [show ((2 * d + i : ℕ) - tw 1 : ℤ) = g + i + (g + tw 1) by omega]
      exact le_antisymm (Submodule.map_le_iff_le_comap.2 fun _ m _ _ => m) fun x m => ⟨x (), m () trivial, rfl⟩
  obtain ⟨φ, adds, w₀⟩ := weighs K h un g w d (by omega) hw (by omega)
  have le (i : Fin (S.width + 1)) : d ≤ 2 * d + i := by omega
  choose φ₁ _ w₁ using fun i : Fin (S.width + 1) => weighs K (sound h le_rfl) un g w (2 * d + i) (by omega) hw (by omega)
  choose φ₂ _ w₂ using fun i (j : Fin (S.width + 1)) => weighs K (sound (sound h le_rfl) (le i)) un g w (2 * d + j) (by omega) hw (by omega)
  obtain ⟨η, η0, lt⟩ := exists_pos_mul_lt (lt_min ε0 r0) (3 * r)
  rw [lt_min_iff] at lt
  obtain ⟨H, H0, round⟩ := round K z adds w₀ (Weighs.sum κ w₁) (Weighs.sum κ fun i => Weighs.sum κ (w₂ i)) (fun r => sum_congr rfl fun i _ => congrArg _ (step h le_rfl i r.1))
    (fun r => by simp only [step (sound h le_rfl) (le _) _ r.1, mul_sum]; exact sum_comm.trans (by simp only [mul_left_comm])) norm η ⟨η0, by nlinarith only [lt.2, r0]⟩
  refine ⟨r * H, fun k => have ⟨μ, t, near⟩ := round k; ⟨r • μ, (t.smul r0.le).mono (by linarith only [lt.1]), @fun Λ α _ _ _ Q N₀ N t f gr sub => ?_⟩⟩
  have gr' := gr.twist t
  have eq : linearCombination ℝ (L.meet X Q (N (d + t : ℕ)) (d + t)) (Ord.act Θ F) = r * ∑ i, κ i * ∑ j, κ j * linearCombination ℝ
      (K.pairing (L.weak X ((L.sec X Q).pi α).spared 1) (fun c => N (c + t)) g (2 * d + j)) ((F.mapDomain (·.bundle m d l)).mapDomain (·.bundle m (2 * d + i) l)) := by
    simp only [Ord.combination_act, Θ, map_sum, Finsupp.linearCombination_single, Fintype.sum_prod_type, mul_sum, Finsupp.linearCombination_mapDomain, smul_eq_mul, mul_assoc]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => congrArg (fun x => r * (κ i * (κ j * x))) (sum_congr rfl fun E n => congrArg (F E * ·) ?_)
    refine .trans ?_ (pair om am (((h E n).bundle am (by omega)).bundle am (by omega)) un (M := L.weak X ((L.sec X Q).pi α).spared 1) (Q := Q) .id (t := t) (k := d + t)
      injective_id (fun _ _ _ => rfl) gr'.spared ((graded_top α f).twist t).spared (fun _ => sub _) (fun b l => ?_)
      (fun b _ m a => by simpa only [show (b + t : ℚ) = (b + t : ℤ) by simp, degree_int] using! (m a trivial).2) (by omega) (by omega) (by omega)).symm
    · rw [Submodule.map_id, hd, Nat.cast_add]; simp only [Ord.bundle_eq, ← List.foldr_append]; rfl
    · exact (defect_congr₂ (by simp [add_right_comm])).trans_le ((free (b + t) (by rw [abs_le] at l; omega)).2 L α f)
  rw [eq]
  refine ((congrArg abs (mul_sub ..).symm).trans_le ((abs_mul ..).trans_le (mul_le_mul_of_nonneg_left (near gr') (abs_nonneg r)))).trans ?_
  rw [abs_of_pos r0, mul_add, ← mul_assoc, ← mul_assoc r H]
  exact add_le_add (mul_le_mul_of_nonneg_right (by nlinarith only [lt.1, r0, η0]) (sum_nonneg fun _ _ => realLength_nonneg)) (by simp only [degreeDefect_shift, le_rfl])

end Kernel
end Layout
end GaussianVarieties.Contract
