import Gln.GaussianModel.Varieties.CycleClasses.ModulesWithClass

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512
namespace GaussianVarieties.Product
open Filter Topology GaussianCohomology GaussianFoundations.Laurent RamanujanBound RamanujanBound.Variety GaussianVarieties.Class Function CategoryTheory Family

variable {F R : Type} [OpField F] [Algebra Qbar F] [OpField R] [Algebra Qbar R] {X Y : Variety Qbar} {S T : Blocks} [e : Embedded X S] [Embedded Y T]
  (γ : Germs F R) (Φ : ℕ → X.Rep R ⥤ Y.Rep R) (sp : ∀ i M, Spaced M → Spaced ((Φ i).obj M)) (N : ℕ → ℝ)

def image {J : Type*} (f : J → ℕ) (M : Family X R J) : Family Y R J := { obj x := (Φ (f x)).obj (M x), spaced _ := sp _ _ inferInstance }

def Soft (J : Type*) : Prop := ∀ (f : J → ℕ) (b) (M : Family X R J), M.SmallFrom b 0 (axesAt X γ f) → (image Φ sp f M).SmallFrom (b.times (N ∘ f)) 0 (axesAt Y γ f) ∧
  ∀ o, Absorbs γ o b f → M.RegularFrom o 0 (axesAt X γ f) → (image Φ sp f M).RegularFrom (o.times (N ∘ f)) 0 (axesAt Y γ f) ∧ ∀ B C : Family X R J, (∀ i, Seq (M i) (B i) (C i)) →
    ∃ u : ∀ i, image Φ sp f M i ⟶ image Φ sp f B i, (∀ i, Seq (Rep.image (u i)) (image Φ sp f B i) (image Φ sp f C i)) ∧
      SmallFrom (o.times (N ∘ f)) 0 (axesAt Y γ f) ⟨fun i => Rep.ker (u i)⟩

variable {γ Φ sp N}

theorem Soft.gauge (t : Soft γ Φ sp N (Case R X)) (add : ∀ i, (Φ i).Additive) (pos : ∀ i, 0 < N i) {μ : ℕ → Y.Rep R → ℝ} (h : Gauge γ μ) :
    Gauge γ fun i M => μ i ((Φ i).obj M) / N i := by
  have div {o : Order (Case R X)} {u v : _ → ℝ} (a : o.times (N ∘ Case.stage) (|u ·|)) (e : ∀ c, v c = u c / N c.stage) : o (|v ·|) :=
    o.le ((o.times_iff fun _ => pos _).1 a) fun c => by rw [e, abs_div, abs_of_pos (pos _)]
  have sub {o : Order (Case R X)} {u v : _ → ℝ} (a : o (|u ·|)) (b : o (|v ·|)) := o.le (o.add a b) fun i => abs_sub (u i) (v i)
  refine ⟨fun o s => div (h.small (t _ _ _ s).1) (by simp only [twist_nil, image, implies_true]), fun o b k a c s => ?_⟩
  have sB := (t _ _ _ s).1
  have rB := ((t _ _ _ s).2 o k fun j l => o.le (o.add (c j l) (a j l)) fun x => (x.seq.defect ..).2.1).1
  have rC := ((t _ b ⟨Case.C⟩ fun j l => b.le (s j l) fun c => (le_add_of_nonneg_left (dim_nonneg ..)).trans (c.seq.dim _).ge).2 o k c).1
  obtain ⟨sA, H⟩ := t _ b ⟨Case.A⟩ fun j l => b.le (s j l) fun c => (le_add_of_nonneg_right (dim_nonneg ..)).trans (c.seq.dim _).ge
  obtain ⟨u, seq, sK⟩ := (H o k a).2 ⟨Case.B⟩ ⟨Case.C⟩ Case.seq
  have rI : RegularFrom (o.times (N ∘ Case.stage)) 0 (axesAt Y γ Case.stage) ⟨fun i => Rep.image (u i)⟩ := fun j l =>
    Order.le _ (Order.add _ (sK.regular j l) ((H o k a).1 j l)) fun i => ((seq_image (u i)).defect ..).2.2
  refine ⟨div (sub (sub (h.add k.times seq rI rC sB) (h.add k.times (seq_image <| u ·) sK.regular rI sA)) (h.small sK)) fun _ => by simp only [twist_nil, image]; ring, ?_⟩
  have := sub (h.pow k.times rB sB Case.ι)
    (h.sub (g := 0) (A := image Φ sp Case.stage (Family.pow ⟨Case.B⟩ Case.ι)) (B := (image Φ sp Case.stage ⟨Case.B⟩).pow Case.ι) k.times.times
      (fills_of (fun c => ⟨_, (bijective_pow (Φ c.stage) c.ι c.B).1⟩) fun j _ => Order.le _ (Order.zero _) fun c =>
        sub_nonpos.2 (dim_congr (Rep.isoOfBijective _ (bijective_pow (Φ c.stage) c.ι c.B)) _).ge)
      (fun j l => ⟨_, rB j l, fun _ => defect_pow ..⟩) fun j l => ⟨_, sB j l, fun _ => (dim_pi ..).trans_le (by simp)⟩)
  rw [Order.times_times _ fun _ => Nat.cast_nonneg _, mul_comm, ← Order.times_times (N := N ∘ Case.stage) _ fun _ => (pos _).le] at this
  exact div this fun _ => by simp only [twist_nil, image]; ring

variable [IsHard (lin R)] [AlgClosed R] {M : Family X R ℕ} {w v : ℕ → ℝ} {x : Λ X γ}

theorem has_congr (h : Has M w x) (p : ∀ i, 0 < v i) (q : ∀ᶠ i in γ.filter, w i = v i) : Has M v x := by
  refine ⟨p, fun j l => ?_, fun j l => ?_, fun m => (h.tendsto m).congr' (q.mono fun _ e => by simp only [e])⟩
  · exact Order.le _ ((nul_times_abs_iff_tendsto p).2 (((nul_times_abs_iff_tendsto h.pos).1 (Order.le _ (h.regular j l) fun _ => (abs_of_nonneg (defect_nonneg ..)).le)).congr'
      (q.mono fun _ e => congrArg (_ / · / _) e))) fun _ => le_abs_self _
  · have := h.small j l
    simp only [bdd, Order.times_iff _ h.pos, Order.times_iff _ p, Order.times_iff _ (γ.volAt_pos S)] at this ⊢
    exact this.imp fun _ k => k.mp (q.mono fun _ e => by simp only [e, imp_self])

variable (γ M w) in
def Steady : Prop := ∀ j ≥ (0 : ℤ), ∃ C ≥ 0, ∀ i, Class.dim (M i) (j • (axesAt X γ id i).deg) ≤ C * (w i * S.volAt (γ.n i))

theorem exists_steady (h : Has M w x) (g : ∀ i, ∀ j ≥ (0 : ℤ), (M i).Good (j • (axesAt X γ id i).deg)) : ∃ v, (∀ i, 0 < v i) ∧ (∀ᶠ i in γ.filter, w i = v i) ∧ Steady γ M v := by
  obtain ⟨C, k⟩ := (Order.times_iff _ (γ.volAt_pos S)).1 ((Order.times_iff _ h.pos).1 (Order.sum _ (.Iic S.width) fun j _ => h.small j j.cast_nonneg))
  let D (i) := ∑ j ∈ .Iic S.width, Class.dim (M i) ((j : ℤ) • (axesAt X γ id i).deg)
  refine ⟨fun i => max (w i) (D i / S.volAt (γ.n i) / (|C| + 1)), fun i => lt_max_of_lt_left (h.pos i), k.mono fun i l => (max_eq_left ?_).symm, fun j l =>
    ⟨((S.width + 1) * 2 ^ (S.width + 1) + 1) ^ (j.natAbs + 1) * (|C| + 1), by positivity, fun i => ?_⟩⟩
  · rw [div_le_comm₀ (by positivity) (h.pos i), div_right_comm]; exact l.trans (by grind)
  have r : (M i).RegularFrom (axesAt X γ id i).deg 0 := fun n => .of_good (by simpa using g i n n.cast_nonneg) inferInstance inferInstance
  have s := r.isSheaf (Stages.ample _ i)
  have chi (j : ℤ) (l : 0 ≤ j) : |ClassSpace.chi (ClassSpace.twist (j • (axesAt X γ id i).deg) (M i).cl)| = Class.dim (M i) (j • (axesAt X γ id i).deg) := by
    rw [ClassSpace.chi_twist_cl s, (Rep.Fine.of_good (g i j l) inferInstance inferInstance).chi, abs_of_nonneg (Rep.dimH_nonneg ..)]
    exact (realModuleDim_congr (.ofBijective _ (Rep.bijective_toCohomology_part (g i j l)))).symm
  have := γ.volAt_pos S i
  beta_reduce
  grw [← le_max_right, ← chi j l]
  refine (zero_add (j • (axesAt X γ id i).deg) ▸ window_le (c := D i) ((normSeminorm ℝ ℝ).comp ClassSpace.chi.toLinearMap) s (generated_system (axesAt X γ id i)) (fun n l => ?_) j).trans_eq (by field_simp)
  rw [zero_add, ← natCast_zsmul]
  exact (chi n n.cast_nonneg).trans_le (Finset.single_le_sum (fun (j : ℕ) _ => dim_nonneg (M i) ((j : ℤ) • _)) (Finset.mem_Iic.2 l))

theorem has_image (h : Has M w x) (t : Soft γ Φ sp N (Case R X)) (t' : Soft γ Φ sp N ℕ) (add : ∀ i, (Φ i).Additive) {c : ℕ → ℝ} (pos : ∀ i, 0 < c i)
    (hc : ∀ i, c i * T.volAt (γ.n i) = N i * S.volAt (γ.n i)) (f : Λ X γ →ₗ[ℝ] Λ Y γ)
    (H : ∀ (E : Family X R ℕ) w x, (∀ i, ∀ j ≥ (0 : ℤ), (E i).Good (j • (axesAt X γ id i).deg)) → Has E w x → Steady γ E w → γ.LimCl (fun i => (w i)⁻¹ • (E i).cl) x →
      (image Φ sp id E).SmallFrom ((bdd T γ).times (c * w)) 0 (axesAt Y γ id) → Has (image Φ sp id E) (c * w) (f x)) : Has (image Φ sp id M) (c * w) (f x) := by
  have N0 (i) : 0 < N i := pos_of_mul_pos_left ((mul_pos (pos i) (γ.volAt_pos T i)).trans_eq (hc i)) (γ.volAt_pos S i).le
  have k (o : Order ℕ) {w : ℕ → ℝ} (p : ∀ i, 0 < w i) : ((o.times fun i => S.volAt (γ.n i)).times w).times (N ∘ id) = (o.times fun i => T.volAt (γ.n i)).times (c * w) := by
    rw [o.times_times fun i => (p i).le, o.times_times (N := N ∘ id) fun i => (N0 _).le, o.times_times (N := c * w) fun i => (mul_pos (pos i) (p i)).le]
    exact congrArg _ (funext fun i => by dsimp; linear_combination -w i * hc i)
  have d (a : ℝ) (w : ℕ → ℝ) (i) : a / (c * w) i / T.volAt (γ.n i) = a / N i / w i / S.volAt (γ.n i) := by simp only [div_div, Pi.mul_apply, mul_right_comm _ (w i), hc]
  have small {M : Family X R ℕ} {w x} (h : Has (γ := γ) M w x) : (image Φ sp id M).SmallFrom ((bdd T γ).times (c * w)) 0 (axesAt Y γ id) := by
    rw [bdd, ← k _ h.pos]; exact (t' _ _ _ h.small).1
  refine ⟨fun i => mul_pos (pos i) (h.pos i), ?_, small h, fun {μ L} m => (h.tendsto (L := L ∘ₗ f) ⟨t.gauge add N0 m.gauge, fun E w x p g s l => ?_⟩).congr fun _ => (d ..).symm⟩
  · rw [nullVolumeOrder, ← k _ h.pos]; exact ((t' _ _ _ h.small).2 _ absorbs.times h.regular).1
  obtain ⟨v, v0, q, st⟩ := exists_steady (has_of_good p g s l) g
  have h := has_congr (has_of_good p g s l) v0 q
  exact ((has_congr (v := c * w) (H E v x g h st (l.congr' (q.mono fun _ e => by rw [e])) (small h)) (fun i => mul_pos (pos i) (p i))
    (q.mono fun _ e => congrArg _ e.symm)).tendsto m).congr fun _ => d ..

end GaussianVarieties.Product
