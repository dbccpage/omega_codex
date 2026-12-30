import Gln.GaussianModel.SteinbergForms.FactorTheorem.Koszul.BoundedExactness
import Gln.GaussianModel.SteinbergForms.FactorTheorem.Koszul.PeakPower

namespace SteinbergForms.Factor.Koszul

open GaussianFoundations Maass RankTwoForms SteinbergRankThree.Half SteinbergRankThree.Lam MeasureTheory Filter Finset
open SteinbergRankThree (AdicField ℓ Bop)
open scoped NNReal

noncomputable section

variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {P Γ H ι : Type} [Leaf P] [TopologicalSpace H]
  [MeasureSpace H] [Group Γ] [MulAction Γ P] [MulAction Γ H] {μ ν ρ τ : σ → H → P → ℝ≥0} {Y : Set P} {Z : Set H} {u v : ℤ}
  {L : Label K P Γ H} {j j' : Cocycle σ P Γ} {Φ Ψ : L.End} {s : L.Fun} {S A U : Finset ι} {c : ι} {k : ℕ}

theorem _root_.Commute.swap_apply (h : Commute Φ Ψ) (s) : Φ (Ψ s) = Ψ (Φ s) := LinearMap.congr_fun h s

open Classical in
theorem isWeight_ite (a : IsWeight μ) (b : IsWeight ν) (Y : Set P) : IsWeight fun i g z => if z ∈ Y then μ i g z else ν i g z := by
  have w (Y : Set P) : IsWeight fun (_ : σ) (_ : H) z => if z ∈ Y then 1 else 0 := .of_bounded fun _ => ⟨1, fun _ _ => by split_ifs <;> simp⟩
  convert ((w Y).mul a).sup ((w Yᶜ).mul b) using 4 with i g z
  by_cases m : z ∈ Y <;> simp [m]

variable (L ι) in
structure Family where
  q : ℕ → ι → L.End
  e : ι → L.End
  j : ℕ → ι → Cocycle σ P Γ
  μ : ℕ → ι → σ → H → P → ℝ≥0
  form : ∀ k c, IsForm L (j k c) (μ k c) (q k c)
  nef : ∀ k c, IsNef (μ k c)
  keeps : ∀ k c, (j k c).Keeps (μ k c)
  proj : ∀ c, IsForm L 1 1 (e c)
  e_mul_e : ∀ c, e c * e c = e c
  e_mul : ∀ k c, e c * q k c = q k c
  commute : ∀ k c d, Commute (q k c) (q k d)
  commute_e : ∀ k {c d}, c ≠ d → Commute (q k c) (e d)
  commute_forms₂ : ∀ c d, Commute (e c) (e d)

namespace Family

variable (F : Family ι L)

def seq (c : ι) : Module.End (Bop K)ᵐᵒᵖ (ℕ → L.Fun) := .pi fun k => F.q k c ∘ₗ .proj k

@[simp] theorem seq_apply (c x k) : F.seq c x k = F.q k c (x k) := rfl

def wt (ρ : σ → H → P → ℝ≥0) (k : ℕ) (S : Finset ι) := ρ * ∏ c ∈ S, F.μ k c

def cc (j : Cocycle σ P Γ) (k : ℕ) (S : Finset ι) := j * ∏ c ∈ S, F.j k c

theorem isNef_prod (k) (S : Finset ι) : IsNef (∏ c ∈ S, F.μ k c) := by simpa only [prod_fn] using IsNef.prod fun c _ => F.nef k c

theorem isWeight_wt (h : IsWeight ρ) (k S) : IsWeight (F.wt ρ k S) := h.mul (F.isNef_prod k S).1

theorem keeps_wt (h : j.Keeps ρ) (k S) : (F.cc j k S).Keeps (F.wt ρ k S) :=
  h.mul (by simpa only [prod_fn] using Cocycle.Keeps.prod fun c _ => F.keeps k c)

theorem wt_mul : F.wt (τ * ρ) k S = τ * F.wt ρ k S := mul_assoc ..

def ball (ρ : σ → H → P → ℝ≥0) (k : ℕ) (S : Finset ι) : AddSubgroup L.Fun where
  carrier := {s | L.Le s (F.wt ρ k S) ∧ ∀ c ∈ S, F.e c s = s}
  zero_mem' := ⟨.zero, by simp⟩
  add_mem' a b := ⟨a.1.add b.1, fun c m => by simp [a.2 c m, b.2 c m]⟩
  neg_mem' a := ⟨a.1.neg, by simpa using a.2⟩

theorem ball_mono (h : s ∈ F.ball ρ k S) (l : ρ ≤ τ) : s ∈ F.ball τ k S := ⟨h.1.trans (mul_le_mul_left l _), h.2⟩

variable [LinearOrder ι]

theorem kos_seq (x S k) : kos F.seq x S k = kos (F.q k) (x · k) S := by simp only [kos, Finset.sum_apply, Pi.smul_apply, seq_apply]

theorem wt_insert (n : c ∉ S) : F.wt ρ k (insert c S) = F.μ k c * F.wt ρ k S := by rw [wt, prod_insert n, mul_left_comm, wt]

theorem cc_insert (n : c ∉ S) : F.cc j k (insert c S) = F.cc j k S * F.j k c := by rw [cc, prod_insert n, ← mul_assoc, mul_right_comm, cc]

theorem q_mem (w : IsWeight ρ) (n : c ∉ S) (h : s ∈ F.ball ρ k S) : F.q k c s ∈ F.ball ρ k (insert c S) :=
  ⟨F.wt_insert n ▸ (F.form k c).le (F.isWeight_wt w ..) h.1, forall_mem_insert .. |>.2
    ⟨LinearMap.congr_fun (F.e_mul k c) s, fun d m => by rw [← (F.commute_e k (by grind)).swap_apply, h.2 d m]⟩⟩

def near (m : MeasurableSet Z) (Y : Set P) (w : IsWeight ρ) : Norms F.seq where
  M S u :=
    { carrier := {x | ∃ τ, Tame Y u τ ∧ ∀ᶠ k in atTop, L.only Z (x k) = x k ∧ x k ∈ F.ball (τ * ρ) k S}
      zero_mem' := ⟨_, .sz u, by simp⟩
      add_mem' := fun ⟨_, a, b⟩ ⟨_, c, d⟩ => ⟨_, a.sup c, (b.and d).mono fun _ ⟨b, d⟩ => ⟨by simp [b.1, d.1],
        add_mem (F.ball_mono b.2 (mul_le_mul_left le_sup_left _)) (F.ball_mono d.2 (mul_le_mul_left le_sup_right _))⟩⟩
      neg_mem' := by simp +contextual }
  mono := fun ⟨τ, a, b⟩ l => ⟨τ, a.mono l, b⟩
  commute c d := LinearMap.ext fun _ => funext fun k => (F.commute k c d).swap_apply _
  map_mem n := fun ⟨τ, a, b⟩ => ⟨τ, a, b.mono fun k b =>
    ⟨by rw [seq_apply, ((F.form ..).commute_only m).swap_apply, b.1], F.q_mem (a.toIsWeight.mul w) n b.2⟩⟩

theorem onto_near (m : MeasurableSet Z) (w : IsWeight ρ) {R} (l : Y ⊆ region P R) (e : ∀ k, F.q k c = Φ ∧ F.μ k c = ν) (a : Poly ν) (b : Poly μ)
    (h : IsLocal L.toCuts μ Ψ) (o : ∀ d ≠ c, (∀ k, Commute Ψ (F.q k d)) ∧ Commute Ψ (F.e d)) (t : Tame Y (-1) τ)
    (r : IsLocal L.toCuts τ (L.only Z * (Φ * Ψ - F.e c))) : (F.near m Y w).Onto c := by
  obtain ⟨E, T⟩ := (b.mul a).tame l
  refine Norms.onto_of_one E (.pi fun k => Ψ ∘ₗ .proj k) (fun d n => LinearMap.ext fun _ => funext fun k => ((o d n).1 k).swap_apply _) ?_
  rintro S u n x ⟨η, p, q⟩
  have f {k} (y : x k ∈ F.ball (η * ρ) k (insert c S)) : Ψ (x k) ∈ F.ball (η * (μ * ν) * ρ) k S := by
    refine ⟨?_, fun d m => by rw [← (o d (by grind)).2.swap_apply, y.2 d (by simp [m])]⟩
    convert h.le (F.isWeight_wt (p.toIsWeight.mul w) ..) y.1 using 1
    change _ = μ * F.wt (η * ρ) _ _
    rw [F.wt_insert n, (e k).2]; simp only [wt]; ring
  refine ⟨⟨_, p.mul T, q.mono fun k q => ⟨((h.commute_only m).swap_apply _).trans (congrArg Ψ q.1), f q.2⟩⟩, _, p.mul t, q.mono fun k q => ?_⟩
  change L.only Z (x k - F.q k c (Ψ (x k))) = x k - F.q k c (Ψ (x k)) ∧ x k - F.q k c (Ψ (x k)) ∈ _
  have z : L.only Z (x k - F.q k c (Ψ (x k))) = x k - F.q k c (Ψ (x k)) := by
    rw [map_sub, ((F.form ..).commute_only m).swap_apply, (h.commute_only m).swap_apply, q.1]
  refine ⟨z, ?_, fun d m => by rw [map_sub, q.2.2 d m, (F.q_mem ((p.mul T).toIsWeight.mul w) n (f q.2)).2 d m]⟩
  convert (r.le (ρ := F.wt (η * ρ) _ _) (F.isWeight_wt (p.toIsWeight.mul w) ..) q.2.1).neg using 1
  · rw [← z]; simp [(e k).1, q.2.2 c (by simp)]
  · simp only [wt]; ring

variable [IsLamination P Γ H]

theorem _root_.SteinbergForms.Factor.IsForm.mem (h : IsForm L j' μ Φ) (m : s ∈ L.sections j) : Φ s ∈ L.sections (j * j') := by
  rw [Label.mem_sections] at *
  exact ⟨by rw [(h.commute_only .univ).swap_apply, m.1], fun γ => by rw [h.act, m.2, (h.commute_only (L.measurable_smul_window γ)).swap_apply]⟩

def global (j : Cocycle σ P Γ) (w : IsWeight ρ) : Norms F.seq where
  M S u :=
    { carrier := {x | ∀ᶠ k in atTop, x k ∈ L.sections (F.cc j k S) ∧ x k ∈ F.ball (sz u * ρ) k S}
      zero_mem' := by simp
      add_mem' a b := (a.and b).mono fun _ ⟨a, b⟩ => ⟨add_mem a.1 b.1, add_mem a.2 b.2⟩
      neg_mem' a := a.mono fun _ a => ⟨neg_mem a.1, neg_mem a.2⟩ }
  mono a l := Eventually.mono a fun _ a => ⟨a.1, F.ball_mono a.2 (mul_le_mul_left (fun _ _ _ => size_mono (mod_cast l)) _)⟩
  commute c d := LinearMap.ext fun _ => funext fun k => (F.commute k c d).swap_apply _
  map_mem n a := Eventually.mono a fun _ a => ⟨F.cc_insert n ▸ (F.form ..).mem a.1, F.q_mem ((isNef_sz _).1.mul w) n a.2⟩

theorem mem_global {w : IsWeight ρ} {x} :
    x ∈ (F.global j w).M S u ↔ ∀ᶠ k in atTop, x k ∈ L.sections (F.cc j k S) ∧ x k ∈ F.ball (sz u * ρ) k S := .rfl

variable {p p' : Polarisation P Γ} {W : Set H} (C : Colouring p W) {a : Fin C.m}

structure IsColour (a : Fin C.m) (c : ι) : Prop where
  q : ∀ k, F.q k c = scalar C a L k
  j : ∀ k, F.j k c = p.cocycle (k + 1)
  μ : ∀ k, F.μ k c = p.weight (k + 1)
  e : F.e c = 1

variable {F C} {r : ℝ≥0}

theorem IsColour.lift_mem (h : F.IsColour C a c) (n : c ∉ S) (l : r < 1) {w : IsWeight ρ} (q : j.Keeps ρ) {m : MeasurableSet Z} {y x : ℕ → L.Fun}
    (b : y ∈ (F.near m {z | r < rel C a z} w).M S u) (e : ∀ᶠ k in atTop, Lifts C a L k (F.cc j k S) (y k) (x k)) :
    x ∈ (F.global j w).M (insert c S) u := by
  obtain ⟨τ, t, b⟩ := b
  rw [mem_global]
  filter_upwards [b, e, absorb_tame C a l t] with k b e s
  refine ⟨?_, ?_, forall_mem_insert .. |>.2 ⟨by simp [h.e], fun d m => ?_⟩⟩
  · rw [F.cc_insert n, h.j, ← HasSum.tsum_eq e]; exact Label.series_mem _
  · rw [F.wt_insert n, h.μ, mul_comm, wt_mul]; exact e.le (F.wt_mul ▸ b.2.1) t.toIsWeight (F.isWeight_wt w ..) (F.keeps_wt q _ _) s
  · have := e.map (F.proj d)
    rw [mul_one, b.2.2 d m] at this; exact HasSum.unique this e

theorem IsColour.drop (h : F.IsColour C a c) (n : c ∉ U) (l : r < 1) {w : IsWeight ρ} (q : j.Keeps ρ) (o : W ⊆ L.window) {N}
    (E : (F.global j w).Exact ∅ (insert c U) N) (b : (F.near (C.measurable a) {z | r < rel C a z} w).Exact ∅ U N) : (F.global j w).Exact ∅ U N := by
  refine E.drop (b.imp fun E b t u x m d => ?_)
  simp only [empty_union] at b
  have z := C.measurable a
  have zz (s) : L.only (C.Z a) (L.only (C.Z a) s) = L.only (C.Z a) s := by simp [Cuts.only_only z z]
  let φ : Module.End (Bop K)ᵐᵒᵖ (ℕ → L.Fun) := .pi fun k => L.only (C.Z a) ∘ₗ .proj k
  have f {S u x} (m : x ∈ (F.global j w).M S u) : φ x ∈ (F.near z {z | r < rel C a z} w).M S u := ⟨_, .sz u, Eventually.mono m fun k m =>
    ⟨zz _, m.2.1.only z (by simp), fun c n => ((F.proj c).commute_only z).symm.swap_apply _ |>.trans (congrArg _ (m.2.2 c n))⟩⟩
  obtain ⟨t', y, b⟩ := b t u (fun S => φ (x S)) (fun S l => f (m S l)) fun S l p => by
    rw [commute_kos fun c _ => LinearMap.ext fun _ => funext fun k => ((F.form k c).commute_only z).swap_apply _]; exact f (d S l p)
  have e : ∀ᶠ k in atTop, ∀ S ∈ U.powerset, Lifts C a L k (F.cc j k S) (y S k) (lift C a L k (F.cc j k S) (y S k)) :=
    (eventually_all_finset _).2 fun S l => let ⟨τ, t, b⟩ := (b S (mem_powerset.1 l)).1
      (b.and (lifts C a L t.1)).mono fun k ⟨b, e⟩ => e (F.isWeight_wt w ..) (F.keeps_wt q _ _) (F.wt_mul ▸ b.2.1)
  simp only [mem_powerset] at e
  refine ⟨t', fun S k => lift C a L k (F.cc j k S) (y S k), fun S s => ⟨h.lift_mem (notMem_mono s n) l q (b S s).1 (e.mono fun _ e => e S s),
    fun N => h.lift_mem (notMem_mono s n) l q ((b S s).2 N) ?_⟩⟩
  filter_upwards [e, m S s] with k e m
  refine .sub ?_ ?_
  · have := lifts_scalar (C := C) (c := a) (k := k) o m.1
    simpa only [Lifts, term, seq_apply, h.q, φ, LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.proj_apply, Module.End.mul_apply,
      Cuts.only_mul _ (isMult_peakPow ..), zz] using this
  · rw [kos_seq, kos_seq]
    refine .sum fun d m => .zsmul ?_ _
    have := (e _ ((erase_subset d S).trans s)).map (F.form k d)
    rwa [← F.cc_insert (notMem_erase _ _), insert_erase m] at this

variable {f : Fin C.m ↪o ι} (h : ∀ a, F.IsColour C a (f a)) (n : ∀ a, f a ∉ A) (w : IsWide p'.ω ρ) (q : j.Keeps ρ)
include h n w q

theorem koszul {x : Finset (Fin C.m) → L.Fun} (m : ∀ S, x S ∈ L.sections (F.cc j k (A ∪ S.image f)) ∧ x S ∈ F.ball ρ k (A ∪ S.image f))
    (e : kos (fun a => F.q k (f a)) x = 0) : ∃ y : Finset (Fin C.m) → L.Fun,
      (∀ S, y S ∈ L.sections (F.cc j k (A ∪ S.image f)) ∧ y S ∈ F.ball ρ k (A ∪ S.image f)) ∧ kos (fun a => F.q k (f a)) y = x := by
  have d (S : Finset _) : Disjoint A (S.image f) := by simp [disjoint_right, n]
  have s (S : Finset _) : L.sections (F.cc j k (A ∪ S.image f)) = L.sections (F.cc j k A * C.net.cocycle (∑ _ ∈ S, (k + 1 : ℝ))) :=
    Label.sections_congr fun γ => (eventually_exponent_nat_mul #S (k + 1)).mono fun i e => funext fun z => by
      simp only [sum_const, nsmul_eq_mul, cc, prod_union (d S), prod_image f.injective.injOn, (h _).j]; simp [e, mul_assoc, pow_mul']
  have l (S : Finset _) (s) : L.Le s (F.wt ρ k (A ∪ S.image f)) ↔ L.Le s (F.wt ρ k A * C.net.weight (∑ _ ∈ S, (k + 1 : ℝ))) := by
    constructor <;> refine fun l => le_congr l ((eventually_exponent_nat_mul #S (k + 1)).mono fun i e g z => ?_) <;>
      simp only [sum_const, nsmul_eq_mul, wt, prod_union (d S), prod_image f.injective.injOn, (h _).μ] <;>
      simp [Polarisation.weight, e, mul_assoc, pow_mul']
  suffices ∀ B ⊆ A, ∃ y : Finset (Fin C.m) → L.Fun, (∀ S, y S ∈ L.sections (F.cc j k (A ∪ S.image f)) ∧ L.Le (y S) (F.wt ρ k (A ∪ S.image f)) ∧
      ∀ c ∈ B, F.e c (y S) = y S) ∧ kos (fun a => F.q k (f a)) y = x from (this A subset_rfl).imp fun y b =>
    ⟨fun S => ⟨(b.1 S).1, (b.1 S).2.1, forall_mem_union.2 ⟨(b.1 S).2.2, by simp [(h _).e]⟩⟩, b.2⟩
  intro B
  induction B using Finset.induction with
  | empty =>
    simp only [(h _).q] at e ⊢
    obtain ⟨y, a, b⟩ := C.net.koszul L (w.mul_right (F.isNef_prod k A)) (F.keeps_wt q k A) (w := fun _ => k + 1) (fun _ => by positivity)
      (fun S => ⟨s S ▸ (m S).1, (l S _).1 (m S).2.1⟩) e
    exact fun _ => ⟨y, fun S => ⟨s S ▸ (a S).1, (l S _).2 (a S).2, by simp⟩, b⟩
  | insert c B _ i =>
    intro o
    obtain ⟨y, a, b⟩ := i ((subset_insert ..).trans o)
    have o := o (mem_insert_self ..)
    refine ⟨fun S => F.e c (y S), fun S => ⟨by simpa using (F.proj c).mem (a S).1, by simpa using (F.proj c).le (F.isWeight_wt w.1 ..) (a S).2.1,
      forall_mem_insert .. |>.2 ⟨LinearMap.congr_fun (F.e_mul_e c) _, fun d m => by rw [(F.commute_forms₂ ..).swap_apply, (a S).2.2 d m]⟩⟩, ?_⟩
    ext1 S
    rw [commute_kos fun a _ => (F.commute_e k (ne_of_mem_of_not_mem o (n a)).symm).symm, b, (m S).2.2 c (by simp [o])]

theorem exact_colours : (F.global j w.1).Exact A (univ.image f) 0 := by
  refine Norms.exact_of_embedding f fun t u x m d => ?_
  have v (u) : IsWide p'.ω (sz u * ρ) := w.mul_left (isNef_sz u)
  have : ∀ᶠ k in atTop, ∃ y : Finset (Fin C.m) → L.Fun, ∀ S,
      (y S ∈ L.sections (F.cc j k (A ∪ S.image f)) ∧ y S ∈ F.ball (sz (t ⊔ u) * ρ) k (A ∪ S.image f)) ∧
        x S k - kos (fun a => F.q k (f a)) y S ∈ L.sections (F.cc j k (A ∪ S.image f)) ∧
          x S k - kos (fun a => F.q k (f a)) y S ∈ F.ball (sz u * ρ) k (A ∪ S.image f) := by
    filter_upwards [eventually_all.2 m, eventually_all.2 d] with k m d
    obtain ⟨z, a, b⟩ := koszul h n (v u) (q.mul_left (.const _)) (k := k) (x := kos (fun a => F.q k (f a)) (x · k))
      (by simpa only [kos, Finset.sum_apply, Pi.smul_apply, seq_apply] using d) (kos_kos (fun _ _ => F.commute ..) _)
    obtain ⟨y, c, e⟩ := koszul h n (v (t ⊔ u)) (q.mul_left (.const _)) (k := k) (x := (x · k) - z) (fun S => ⟨sub_mem (m S).1 (a S).1,
      sub_mem (F.ball_mono (m S).2 (mul_le_mul_left (fun _ _ _ => size_mono (by simp)) _))
        (F.ball_mono (a S).2 (mul_le_mul_left (fun _ _ _ => size_mono (by simp)) _))⟩) (by rw [kos_sub, b, sub_self])
    exact ⟨y, fun S => ⟨c S, by simpa [e] using a S⟩⟩
  obtain ⟨y, b⟩ := this.choice
  exact ⟨t ⊔ u, fun S k => y k S, fun S => ⟨b.mono fun k b => (b S).1, b.mono fun k b => by
    simpa only [Pi.sub_apply, kos, Finset.sum_apply, Pi.smul_apply, seq_apply] using (b S).2⟩⟩

end Family

end

end SteinbergForms.Factor.Koszul
