import Gln.GaussianModel.SteinbergForms.Cycles.ScalarSections.Module.RegularSequences

noncomputable section

namespace SteinbergForms.Scalar

open GaussianFoundations Maass RankTwoForms SteinbergRankThree.Lam Submodule Function Filter
open SteinbergRankThree (Bop)
open scoped ENNReal Finset

variable {K : Lin} [Tensor K] [ValuedField K] {M Λ I T : Type} [AddCommGroup M] [Module (Bop K)ᵐᵒᵖ M] [LinearOrder I] [Fintype I]

section

variable {y : I → Endo K M} {ρ : I → ℕ} {x : I → ℕ → Endo K M} {A B C : Finset I → ComplexSubmodule K M}

variable (y A B) in
def cutBy (t s : Finset I) : ComplexSubmodule K M := B s ⊔ ⨆ j ∈ t, (A (s.erase j)).map (y j)

theorem cubeCohomDim_le_of_regular (a : IsCube y A) (b : IsCube y B) {e}
    (h : ∀ s, ∀ t ⊆ s, ∀ i ∉ s, (∀ j ∈ t, j < i) → quot (A s ⊓ comap (y i) (cutBy y A B t (insert i s))) (cutBy y A B t s) ≤ e) {k : ℤ}
    (lt : k < Fintype.card I) : cubeCohomologyDim y A B k ≤ Fintype.card I * (2 ^ Fintype.card I * e) := by
  let C (t s : Finset I) := if t ⊆ s then cutBy y A B t s else ⊤
  have cube (t : Finset I) : IsCube (t.piecewise 0 y) A ∧ IsCube (t.piecewise 0 y) (C t) := by
    have c (i j) : Commute (t.piecewise 0 y i) (t.piecewise 0 y j) := by simp only [Finset.piecewise]; split_ifs <;> simp [a.comm]
    constructor <;> refine ⟨c, fun {s i v} n m => ?_⟩ <;> by_cases o : i ∈ t <;> simp only [Finset.piecewise, o, ite_true, ite_false]
    exacts [zero_mem _, a.mem n m, zero_mem _, by
      simp only [C, Finset.subset_insert_iff_of_notMem o] at m ⊢
      split_ifs at m ⊢ with l
      swap; trivial
      refine (sup_le (fun _ m => mem_sup_left (b.mem n m)) (iSup₂_le fun j k => map_le_iff_le_comap.2 fun v m => ?_) : _ ≤ comap (y i) (cutBy ..)) m
      exact mem_sup_right (mem_iSup_of_mem j (mem_iSup_of_mem k ⟨y i v, Finset.erase_insert_of_ne (ne_of_mem_of_not_mem k o).symm ▸ a.mem (by simp [n]) m,
        LinearMap.congr_fun (a.comm j i) v⟩))]
  suffices ∀ t : Finset I, cubeCohomologyDim y A B k ≤ cubeCohomologyDim (t.piecewise 0 y) A (C t) k + #t * (2 ^ Fintype.card I * e) by
    grw [this .univ, cubeCohomDim_le_sum_quot, Finset.sum_eq_zero fun s m => quot_eq_zero (by simp [C, show s ≠ .univ by rintro rfl; simp_all])]; simp
  intro t
  induction t using Finset.induction_on_max with
  | empty => simp [C, cutBy]
  | insert i t max ih =>
    have n : i ∉ t := fun m => (max i m).false
    obtain ⟨p, q⟩ := (cube t).1.split (cube t).2 i
    have ey : update (t.piecewise 0 y) i 0 = (insert i t).piecewise 0 y := by rw [Finset.piecewise_insert]; rfl
    rw [ey] at p q
    have eq {s} (m : i ∈ s) : splitBot (t.piecewise 0 y) A (C t) i s = C (insert i t) s := by
      by_cases l : t ⊆ s <;> simp only [splitBot, C, cutBy, Finset.iSup_insert, Finset.insert_subset_iff] <;> simp [m, l, n, sup_assoc, sup_comm (Submodule.map ..)]
    grw [ih, cubeCohomDim_le_split (cube t).1 (cube t).2 i, ey, (cubeCohomDim_exact_inequalities p q (cube _).2 (fun s => by
      by_cases m : i ∈ s; exacts [(eq m).le, by simp [C, Finset.insert_subset_iff, m]]) k).1, Finset.card_insert_of_notMem n, Nat.cast_succ, add_one_mul,
      add_right_comm, add_assoc]
    gcongr ?_ + (_ + ?_)
    · refine (cubeCohomDim_congr (f := fun _ => .id) p (cube _).2 (fun s => ?_) (by simp) k).le
      unfold splitTop; split
      exacts [⟨id, fun _ => .rfl, fun v m => ⟨v, m, by simp⟩⟩, ⟨And.left, fun _ => .rfl, fun _ _ => ⟨0, by simp [C, Finset.insert_subset_iff, *]⟩⟩]
    refine (cubeCohomDim_le_sum_quot ..).trans ((Finset.sum_le_sum_of_subset (Finset.subset_univ _)).trans ((Finset.sum_le_card_nsmul _ _ e fun s _ => ?_).trans (by simp)))
    by_cases m : i ∈ s
    · exact (quot_eq_zero (eq m ▸ inf_le_right)).trans_le bot_le
    by_cases l : t ⊆ s
    · exact (quot_mono (inf_le_of_left_le (by simp [splitTop, C, m, n, l.trans (Finset.subset_insert ..)])) (by simp [splitBot, C, m, l])).trans (h s t l i m max)
    · exact (quot_eq_zero (by simp [splitBot, C, m, l])).trans_le bot_le

omit [Fintype I] in
theorem Stable.pi {A : T → Finset I → ComplexSubmodule K M} (h : ∀ t, Stable x (A t)) (u) : Stable (fun i c => (x i c).compLeft T) fun s => pi u (A · s) :=
  ⟨fun _ _ _ _ n => LinearMap.ext fun _ => funext fun t => LinearMap.congr_fun ((h t).comm _ _ _ _ n) _, fun c n m t k => (h t).mem c n (m t k)⟩

theorem multiCubeCohomologyDim_pi {A B : T → Finset I → ComplexSubmodule K M} (a : ∀ t, Stable x (A t)) (b : ∀ t, Stable x (B t)) (u : Finset T) (k) :
    multiCubeCohomologyDim ρ (fun i c => (x i c).compLeft T) (fun s => pi .univ (A · s)) (fun s => pi u (B · s)) k ≤ ∑ t ∈ u, multiCubeCohomologyDim ρ x (A t) (B t) k := by
  classical
  induction u using Finset.induction with
  | empty => exact (multiCubeCohomologyDim_eq_zero fun _ _ => .of_le (by simp)).le
  | insert t u n ih =>
    grw [(multiCubeCohomologyDim_exact ρ (.pi a _) (.pi b _) (.pi b u) (fun _ _ m t k => m t (by simp_all)) k).1, ih, Finset.sum_insert n, add_comm]
    refine add_le_add_left (multiCubeCohomologyDim_congr (f := fun _ => .proj t) ((Stable.pi a .univ).inf (.pi b u)) (b t) (fun s => ⟨fun m => m.1 t trivial,
      fun m => by simpa using fun _ => m.2, fun v m => ⟨Pi.single t v, ⟨fun j _ => ?_, fun j l => ?_⟩, by simp⟩⟩) (by simp) k).le _
    all_goals by_cases e : j = t <;> simp_all

omit [Fintype I] in
theorem multiCubeCohomologyDim_factor (a : Stable x A) (b : Stable x B) (c : Stable x C) (k) : multiCubeCohomologyDim ρ x (A ⊓ C) (C ⊓ B) k ≤
    multiCubeCohomologyDim ρ x A (C ⊓ B) k + (multiCubeCohomologyDim ρ x A (C ⊔ A ⊓ B) (k - 1) + (multiCubeCohomologyDim ρ x A (C ⊓ B) (k - 1) + multiCubeCohomologyDim ρ x A B (k - 1 - 1))) := by
  grw [(multiCubeCohomologyDim_exact ρ a (c.inf b) c inf_le_left k).2.1, (multiCubeCohomologyDim_exact ρ a c (c.sup (a.inf b)) le_sup_left _).1, ← (multiCubeCohomologyDim_exact ρ a (c.inf b) b inf_le_right _).2.1]
  gcongr
  refine ge_of_eq (multiCubeCohomologyDim_congr (f := fun _ => .id) (A' := A ⊓ (C ⊔ A ⊓ B)) (B := C ⊓ B) (a.inf b) c
    (fun s => ⟨fun m => ⟨m.1, mem_sup_right m⟩, fun m => ⟨(⟨·, m.2⟩), And.left⟩, fun v m => ?_⟩) (by simp) _)
  obtain ⟨u, p, w, q, rfl⟩ := mem_sup.1 m.2
  exact ⟨w, q, by simpa⟩

end

namespace Cox

variable [AddCommGroup Λ] [PartialOrder Λ] [IsOrderedAddMonoid Λ] {C : Cox K M Λ} {N N' : Mod K M Λ} {ρ : I → ℕ} {v : I → Λ} {x : I → ℕ → C.R} {u w : Λ}
  {P : Set C.R} {e : ℝ≥0∞}

theorem Regular.cubeCohomDim_eq_zero_of_lt_card {y : I → C.R} (r : C.Regular N v y .univ) (h : C.Good N) (d : ∀ i, C.Deg (v i) (y i)) (m : w ∈ N.dom) {k : ℤ}
    (lt : k < Fintype.card I) : cubeCohomologyDim (C.act <| y ·) (fun s => N.A (w + ∑ i ∈ s, v i)) (fun s => N.B (w + ∑ i ∈ s, v i)) k = 0 := by
  refine bot_unique ((cubeCohomDim_le_of_regular (e := 0) (h.top.cube d w) (h.bot.cube d w) (fun s t l i n _ => le_of_eq (almost_iff_le.2 fun z p => ?_)) lt).trans
    (by simp))
  have e {s} (l : t ⊆ s) : fullHull (cutBy (C.act <| y ·) (fun s => N.A (w + ∑ i ∈ s, v i)) (fun s => N.B (w + ∑ i ∈ s, v i)) t s) =
      (C.cuts N v y t).B (w + ∑ i ∈ s, v i) := by
    simp +contextual only [cutBy, cuts, fun j m => Finset.sum_erase_eq_sub (f := v) (@l j m), add_sub_assoc]
  refine e l ▸ (r t (by simp) i (by simp) (by grind)).inj ?_ z p.1 ?_
  · exact h.upper (le_sub_iff_add_le.2 (add_le_add_right (Finset.sum_le_sum_of_subset_of_nonneg l fun i _ _ => C.nonneg (d i)) w)) m
  rw [add_assoc, add_comm _ (v i), ← Finset.sum_insert n, ← e (by grind)]; exact le_hull _ p.2

variable (d : ∀ i c, C.Deg (v i) (x i c))
include d

theorem Free.coh_le_pow [C.Ample] (f : C.Free P u) (h : C.Good N) (m : w ∈ N.dom) {n : ℕ} (j : ℕ)
    (le : ∀ l ≤ j, ∀ k, C.coh N ρ v x (w + (n + l) • u) k ≤ e) : ∀ l ≤ n, C.coh N ρ v x (w + l • u) j ≤ (2 * n + 1) ^ j * e := by
  induction j using Nat.strong_induction_on generalizing N w e with | _ j ih
  obtain ⟨a, r⟩ := f.reg h
  have s (l : ℕ) := r.coh_le h (h.add_mem m (nsmul_nonneg f.nonneg l)) ρ d
  have eq (l : ℕ) : w + l • u + u = w + (l + 1) • u ∧ w + u + l • u = w + (l + 1) • u := by constructor <;> module
  simp only [eq] at s
  obtain ⟨c, b, k⟩ : ∃ c, e + n * c ≤ (2 * n + 1) ^ j * e ∧ ∀ l ≤ n, C.coh (C.cut N u a) ρ v x (w + (l + 1) • u) (j - 1) ≤ c := by
    obtain _ | j := j
    · exact ⟨0, by simp, fun _ _ => (multiCubeCohomologyDim_of_neg (by simp)).le⟩
    refine ⟨(2 * n + 1) ^ j * (2 * e), ?_, ?_⟩
    · calc _ ≤ (2 * n + 1) ^ j * e + n * ((2 * n + 1) ^ j * (2 * e)) := add_le_add_left (le_mul_of_one_le_left' (one_le_pow₀ le_add_self)) _
        _ = _ := by ring
    simpa [eq] using ih j (by simp) (w := w + u) (e := 2 * e) (r.good h) (by simpa [cut]) fun l p k => by
      grw [(eq _).2, (s _ k).2, add_assoc n, le l (by omega), le (l + 1) (by omega), two_mul]
  suffices ∀ t l, l + t = n → C.coh N ρ v x (w + l • u) j ≤ e + t * c from fun l p => (this (n - l) l (by omega)).trans (by grw [Nat.sub_le, b])
  intro t
  induction t with intro l p
  | zero => simpa [← p] using le 0 (by simp) j
  | succ t ih => grw [(s l j).1, ih (l + 1) (by omega), k l (by omega), Nat.cast_succ, add_one_mul, add_assoc]

omit d

variable (C N) in
def Lifts (B B' : Λ → ComplexSubmodule K M) (O : Λ → C.R → Prop) (W : Set Λ) (u : Λ) (a : C.R) : Prop := ∃ Φ : ∀ w, N.A w →ₗ[(Bop K)ᵐᵒᵖ] M, ∀ w ∈ W, ∀ s,
  Φ w s ∈ N.A (w + u) ∧ Φ w s - C.act a s ∈ B (w + u) ∧ (s.1 ∈ N.B w → Φ w s ∈ B' (w + u)) ∧
    ∀ v f w' (t : N.A w'), O v f → w' = w + v → t.1 = C.act f s → Φ w' t = C.act f (Φ w s)

variable {B B' : Λ → ComplexSubmodule K M} {O : Λ → C.R → Prop} {W : Set Λ}

omit [IsOrderedAddMonoid Λ] in
theorem lifts_span (a : C.Acts N.A) (b : C.Acts B) (b' : C.Acts B') (h : ∀ a ∈ P, C.Lifts N B B' O W u a) : ∀ a ∈ span C.k P, C.Lifts N B B' O W u a := by
  intro _ m
  induction m using span_induction with
  | mem _ m => exact h _ m
  | zero => exact ⟨0, by simp⟩
  | add y z _ _ p q =>
    obtain ⟨⟨Φ, p⟩, Ψ, q⟩ := And.intro p q
    refine ⟨Φ + Ψ, fun w m s => ?_⟩
    obtain ⟨⟨p₁, p₂, p₃, p₄⟩, q₁, q₂, q₃, q₄⟩ := And.intro (p w m s) (q w m s)
    exact ⟨add_mem p₁ q₁, by simpa [add_sub_add_comm] using add_mem p₂ q₂, fun k => add_mem (p₃ k) (q₃ k),
      fun v f w' t o e k => by simp [p₄ v f w' t o e k, q₄ v f w' t o e k]⟩
  | smul t y _ p =>
    obtain ⟨Φ, p⟩ := p
    refine ⟨fun w => C.act (algebraMap _ _ t) ∘ₗ Φ w, fun w m s => ?_⟩
    obtain ⟨p₁, p₂, p₃, p₄⟩ := p w m s
    exact ⟨by simpa using a (C.const t) p₁, by simpa [Algebra.smul_def] using b (C.const t) p₂, fun k => by simpa using b' (C.const t) (p₃ k),
      fun v f w' t o e k => by simp [p₄ v f w' t o e k, C.act_comm f]⟩

include d in
theorem coh_le_of_lifts [C.Ample] (h : C.IsMod N) (g : C.Good { N with B }) (b' : C.Acts B') (le : N.B ≤ B) (le' : B' ≤ B) (f : C.Free P u)
    (lift : ∀ a ∈ P, C.Lifts N B B' O W u a) (o : ∀ i c, O (v i) (x i c)) (m : w ∈ N.dom) (inside : ∀ s, w + ∑ i ∈ s, v i ∈ W) (j : ℕ)
    (free : ∀ k ≤ (j : ℤ), C.coh { N with B := B' } ρ v x (w + u) k ≤ e) (lower : ∀ k < (j : ℤ), ∀ l ≤ j + 1, C.coh { N with B } ρ v x (w + l • u) k ≤ e)
    (layer : ∑ s, (∏ i ∈ sᶜ, ρ i : ℕ) * quot (N.A (w + ∑ i ∈ s, v i) ⊓ B (w + ∑ i ∈ s, v i)) (N.B (w + ∑ i ∈ s, v i)) ≤ e) :
    C.coh N ρ v x w j ≤ ((j + 3) * 2 ^ (j + 1) + 3) * e := by
  obtain ⟨y, p, r⟩ := exists_regular (J := Fin (j + 1)) (S := {{ N with B }}) (fun _ => f) (by simp) (by simpa) .univ
  replace r := r _ rfl
  choose Φ φ using fun c => lift _ (p c).1
  replace φ (c s) := φ c _ (inside s)
  replace p (c) := (p c).2
  let X (i c) := (C.act (x i c)).compLeft (Finset (Fin (j + 1)))
  let ω (t : Finset (Fin (j + 1))) (s : Finset I) := w + #t • u + ∑ i ∈ s, v i
  have eω (t : Finset (Fin (j + 1))) (s) : w + ∑ i ∈ s, v i + ∑ _ ∈ t, u = ω t s := by simp [ω, add_right_comm]
  have ω₁ (c s) : ω {c} s = w + ∑ i ∈ s, v i + u := by simp [← eω]
  let A (s) : ComplexSubmodule K (Finset (Fin (j + 1)) → M) := pi .univ fun t => N.A (ω t s)
  let D (B : Λ → ComplexSubmodule K M) (k : ℕ) (s) : ComplexSubmodule K (Finset (Fin (j + 1)) → M) := pi {t | #t = k} fun t => B (ω t s)
  have sA : Stable X A := .pi (fun _ => h.top.stable d _) _
  have sD {B} (b : C.Acts B) (k) : Stable X (D B k) := .pi (fun _ => b.stable d _) _
  have sum {B} (b : C.Acts B) {k i} (l : C.coh { N with B } ρ v x (w + k • u) i ≤ e) : multiCubeCohomologyDim ρ X A (D B k) i ≤ 2 ^ (j + 1) * e := by
    have := (multiCubeCohomologyDim_pi (ρ := ρ) (fun t : Finset (Fin (j + 1)) => h.top.stable d (w + #t • u)) (fun t => b.stable d (w + #t • u)) {t | #t = k} i).trans
      (Finset.sum_le_card_nsmul _ _ e fun t m => by rwa [(Finset.mem_filter.1 m).2])
    grw [nsmul_eq_mul, Finset.card_le_univ] at this; rw [Finset.coe_filter_univ] at this; simpa using! this
  let κ := kosMap (C.act <| y ·)
  have cube {B} (b : C.Acts B) (s) : IsCube (C.act <| y ·) fun t => B (ω t s) := by simpa only [eω] using b.cube p (w + ∑ i ∈ s, v i)
  have hom {k Q} (q : Stable X Q) (l : ∀ s, Q s ≤ comap κ (D B k s)) : IsHom X A Q X A (D B k) fun _ => κ :=
    ⟨sA, q, sA, sD g.bot k, (cube h.top _).top.mem (k := 0), fun _ m => l _ m, fun _ _ _ _ _ _ _ _ => by simp [X, κ, kos, C.act_comm (y _)]⟩
  have κD (k s) : D B k s ≤ comap κ (D B (k + 1) s) := fun _ m _ e => kos_mem fun c l =>
    (cube g.bot s).erase l (m _ (Nat.succ_injective ((Finset.card_erase_add_one l).trans e)))
  let Q (k s) := D B k s ⊔ (A s).map κ
  have sQ (k) : Stable X (Q (k + 1)) := (hom (sD g.bot k) (κD k)).coker
  have coker (i k : ℕ) (l : k + i ≤ j) : multiCubeCohomologyDim ρ X A (Q (k + 1)) (i - 1) ≤ i * (2 ^ (j + 1) * e) := by
    induction i generalizing k with
    | zero => exact (multiCubeCohomologyDim_of_neg (by simp)).trans_le bot_le
    | succ i ih =>
      have t := ((hom (k := k + 1 + 1) (sQ k) fun s => sup_le (κD _ s) (map_le_iff_le_comap.2 fun _ _ => by
        rw [Submodule.mem_comap, Submodule.mem_comap, (cube h.top s).top.sq]; exact zero_mem _)).exact ρ i).1
      rw [multiCubeCohomologyDim_eq_zero (A := fun s => A s ⊓ _) fun s _ => ?_] at t
      · grw [sum g.bot (lower _ (by omega) _ (by omega)), ih (k + 1) (by omega)] at t; simpa [add_one_mul, add_comm] using t
      have z := r.cubeCohomDim_eq_zero_of_lt_card (w := w + ∑ i ∈ s, v i) g p (g.add_mem m (Finset.sum_nonneg fun i _ => C.nonneg (d i 0))) (k := (k + 1 : ℕ)) (by simp; omega)
      simpa only [cubeCohomologyDim, hdim, eω, ← Nat.cast_succ, Nat.cast_inj] using! z
  let Ψ (s) : N.A (w + ∑ i ∈ s, v i) →ₗ[(Bop K)ᵐᵒᵖ] (Finset (Fin (j + 1))) → M := .pi fun t => if #t = 1 then ∑ c ∈ t, Φ c _ else 0
  have hΨ (s z c) : Ψ s z {c} = Φ c _ z := by simp [Ψ]
  have one {B s z} : z ∈ D B 1 s ↔ ∀ c, z {c} ∈ B (w + ∑ i ∈ s, v i + u) := by simp [D, Finset.card_eq_one, ω₁]
  have mΨ (s z) : Ψ s z ∈ A s := fun t _ => by
    by_cases e : #t = 1
    · obtain ⟨c, rfl⟩ := Finset.card_eq_one.1 e; simpa [hΨ, ω₁] using (φ c s z).1
    · simp [Ψ, e]
  let L (s) := D B' 1 s ⊔ (⊤ : ComplexSubmodule K _).map (Ψ s)
  have sL : Stable X L := ⟨sA.comm, fun {s i z} c n m => by
    obtain ⟨a, -, k⟩ := mem_sup_map.1 m
    refine mem_sup_map.2 ⟨⟨_, (h.top.stable d w).mem c n a.2⟩, trivial, one.2 fun l => ?_⟩
    rw [Pi.sub_apply, hΨ, (φ l s a).2.2.2 _ _ _ _ (o i c) (by rw [Finset.sum_insert n]; abel) rfl]
    simpa [X, hΨ] using one.1 ((sD b' 1).mem c n k) l⟩
  have near {s z a} (k : z - Ψ s a ∈ D B' 1 s) (c) : z {c} - C.act (y c) a ∈ B (w + ∑ i ∈ s, v i + u) := by
    simpa [hΨ] using add_mem (le' _ (one.1 k c)) (φ c s a).2.1
  have inj {s a} (k : a ∈ N.A (w + ∑ i ∈ s, v i)) := (g.cuts_empty _ y ▸ r ∅ (by simp) 0 (by simp) (by simp)).inj
    (g.add_mem m (Finset.sum_nonneg fun i _ => C.nonneg (d i 0))) a k
  have single {s a} (k : a ∈ N.A (w + ∑ i ∈ s, v i)) : Pi.single ∅ a ∈ A s := fun t _ => by by_cases e : t = ∅ <;> simp [e, ω, k]
  have e₁ : C.coh { N with B } ρ v x w j = multiCubeCohomologyDim ρ X (A ⊓ Q 1) (D B 1) j :=
    multiCubeCohomologyDim_congr (f := fun _ => κ ∘ₗ .single _ (fun _ : Finset (Fin (j + 1)) => M) ∅) (A' := A ⊓ Q 1) (h.top.stable d w) (sD g.bot 1) (fun s =>
      ⟨fun k => ⟨(cube h.top s).top.mem (k := 0) (single k), mem_sup_right (mem_map_of_mem (single k))⟩,
        fun k => by simpa [one, κ] using ⟨fun t => inj k (t 0), fun t c => g.bot (p c) t⟩, fun z k =>
        let ⟨a, p, q⟩ := mem_sup_map.1 k.2; ⟨a ∅, by simpa [ω] using p ∅, by simpa [one, κ] using q⟩⟩) (by simp [one, κ, X, C.act_comm (y _)]) j
  have e₂ : multiCubeCohomologyDim ρ X (A ⊓ L) (L ⊓ D B 1) j = multiCubeCohomologyDim ρ X (A ⊓ Q 1) (D B 1) j :=
    multiCubeCohomologyDim_congr (f := fun _ => .id) (A' := A ⊓ Q 1) (B := L ⊓ D B 1) (sA.inf sL) (sD g.bot 1) (fun s =>
    ⟨fun k => let ⟨a, _, q⟩ := mem_sup_map.1 k.2; ⟨k.1, mem_sup_map.2 ⟨_, single a.2, by simpa [one, κ] using near q⟩⟩, fun k => ⟨(⟨k.2, ·⟩), And.right⟩,
      fun z k => by
        obtain ⟨a, p, q⟩ := mem_sup_map.1 k.2
        let b : N.A (w + ∑ i ∈ s, v i) := ⟨a ∅, by simpa [ω] using p ∅⟩
        exact ⟨Ψ s b, ⟨mΨ s b, mem_sup_right ⟨b, trivial, rfl⟩⟩, one.2 fun c => by simpa [hΨ, κ, b] using sub_mem (one.1 q c) (φ c s b).2.1⟩⟩) (by simp) j
  have e₃ : multiCubeCohomologyDim ρ X A (L ⊔ A ⊓ D B 1) (j - 1) = multiCubeCohomologyDim ρ X A (Q 1) (j - 1) := multiCubeCohomologyDim_congr (f := fun _ => .id) sA (sQ 0) (fun s =>
    ⟨id, fun {z} m => ⟨fun k => by
      obtain ⟨a, p, q⟩ := mem_sup_map.1 k
      let b : N.A (w + ∑ i ∈ s, v i) := ⟨a ∅, by simpa [ω] using p ∅⟩
      exact Submodule.mem_sup.2 ⟨Ψ s b, mem_sup_right ⟨b, trivial, rfl⟩, _,
        ⟨sub_mem m (mΨ s b), one.2 fun c => by simpa [hΨ, κ, b] using sub_mem (one.1 q c) (φ c s b).2.1⟩, add_sub_cancel ..⟩, fun k => by
      obtain ⟨_, l, _, b, rfl⟩ := Submodule.mem_sup.1 k
      obtain ⟨a, -, q⟩ := mem_sup_map.1 l
      exact add_mem (mem_sup_map.2 ⟨_, single a.2, by simpa [one, κ] using near q⟩) (mem_sup_left b.2)⟩, fun z m => ⟨z, m, by simp⟩⟩) (by simp) _
  have small (k) (l : k ≤ (j : ℤ)) : multiCubeCohomologyDim ρ X A (L ⊓ D B 1) k ≤ 2 ^ (j + 1) * e + e := by
    refine (multiCubeCohomologyDim_exact ρ sA (sD b' 1) (sL.inf (sD g.bot 1)) (fun s => le_inf le_sup_left (pi_mono fun _ _ => le' _)) k).2.2.trans <|
      add_le_add (sum b' (by simpa using free k l)) ((multiCubeCohomologyDim_le ..).trans (le_trans (Finset.sum_le_sum_of_subset (Finset.subset_univ _)) (le_trans ?_ layer)))
    gcongr ∑ s, _ * ?_ with s
    refine (quot_le_of_surjective (Ψ s) (A := (B (w + ∑ i ∈ s, v i)).comap (Submodule.subtype _)) (B := (N.B (w + ∑ i ∈ s, v i)).comap (Submodule.subtype _))
      (fun a k => one.2 fun c => hΨ .. ▸ (φ c s a).2.2.1 k) fun z k => ?_).trans (quot_le_of_injective (Submodule.subtype _) (fun a k => ⟨a.2, k⟩) fun _ _ => id)
    obtain ⟨a, -, q⟩ := mem_sup_map.1 k.2.1
    exact ⟨a, inj a.2 ((Submodule.sub_mem_iff_right _ (one.1 k.2.2 0)).1 (near q 0)), q⟩
  have a := multiCubeCohomologyDim_factor (ρ := ρ) sA (sD g.bot 1) sL j
  grw [e₂, ← e₁, e₃, small j le_rfl, small (j - 1) (by simp), coker j 0 (by simp), sum g.bot (lower _ (by omega) 1 (by simp))] at a
  exact ((multiCubeCohomologyDim_exact ρ (h.top.stable d w) (h.bot.stable d w) (g.bot.stable d w) (fun _ => le _) j).1.trans (add_le_add a
    ((multiCubeCohomologyDim_le ..).trans ((Finset.sum_le_sum_of_subset (Finset.subset_univ _)).trans layer)))).trans_eq (by ring)

end Cox

end SteinbergForms.Scalar
