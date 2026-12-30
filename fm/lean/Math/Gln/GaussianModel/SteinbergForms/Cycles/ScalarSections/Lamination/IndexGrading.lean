import Gln.GaussianModel.SteinbergForms.Cycles.ScalarSections.Lamination.ForestModule
import Gln.GaussianModel.SteinbergForms.Cycles.ScalarSections.Module.Depth

noncomputable section

namespace SteinbergForms.Scalar

open GaussianFoundations Maass RankTwoForms SteinbergRankThree.Lam Filter Function Finset
open SteinbergRankThree (AdicField)
open scoped ENNReal

variable [SteinbergForms.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] [LinearOrder I]
  {R : Minors.Roots K V}

structure IsIdeal (B : R.pi.Sub) : Prop where
  full : SteinbergRankThree.Lam.Full B
  mem (f) {s} : s ∈ B → (cox R).act f s ∈ B

variable (J : ℕ → R.pi.Sub)

structure Raises (v : V → Width) (r : ℕ) (f : functions σ V) : Prop where
  deg : HasWidth v f.1
  mem {w j s} : s ∈ coxTopSubspace R w → s ∈ J j → (cox R).act f s ∈ J (j + r)

def idealCoh (B : ℕ → R.pi.Sub) (v : I → V → Width) (r : I → ℕ) (x : I → functions σ V) (w : V → Width) (j : ℕ) : ℤ → ℝ≥0∞ :=
  multiCubeCohomologyDim 1 (fun i _ => (cox R).act (x i)) (fun s => coxTopSubspace R (w + ∑ i ∈ s, v i) ⊓ J (j + ∑ i ∈ s, r i)) fun s => coxTopSubspace R (w + ∑ i ∈ s, v i) ⊓ B (j + ∑ i ∈ s, r i)

variable {J} {u v : V → Width} {r t : ℕ} {f g : functions σ V} {B : R.pi.Sub}

theorem raises_zero (h : ∀ j, IsIdeal (J j)) (d : HasWidth v f.1) : Raises J v 0 f := ⟨d, fun _ => (h _).mem f⟩

theorem IsIdeal.raises (h : IsIdeal B) (d : HasWidth v f.1) : Raises (fun _ => B) v r f := ⟨d, fun _ => h.mem f⟩

theorem Raises.shift (h : Raises J v r f) (a) : Raises (J <| a + ·) v r f := ⟨h.deg, fun p q => add_assoc a .. ▸ h.mem p q⟩

theorem Raises.mul (a : Raises J v r f) (b : Raises J u t g) : Raises J (v + u) (r + t) (f * g) := ⟨a.1.mul b.1 f.2 g.2, fun p q => by
  rw [mul_comm, Cox.act_mul, ← add_assoc]; exact b.mem (cox_acts_scalarSections a.1 p) (a.mem p q)⟩

theorem raises_span (h : ∀ j, IsIdeal (J j)) (p : 0 ≤ v) {P : Set (functions σ V)} (k : ∀ f ∈ P, Raises J v r f) : ∀ f ∈ Submodule.span (cox R).k P, Raises J v r f :=
  fun _ m => Submodule.span_induction k ⟨⟨p, fun _ _ => by simpa using IsNull.zero⟩, fun _ _ => by rw [map_zero]; exact zero_mem _⟩
    (fun _ _ _ _ a b => ⟨a.1.add b.1, fun p q => by rw [map_add]; exact add_mem (a.mem p q) (b.mem p q)⟩)
    (fun t _ _ a => by simpa only [zero_add, Algebra.smul_def] using (raises_zero (f := algebraMap _ _ t) h (.const t)).mul a) m

omit [Fintype I] in
theorem stable_of_raises {v : I → _} {r : I → _} {x : I → _} (h : ∀ i, Raises J (v i) (r i) (x i)) (w : V → Width) (j : ℕ) :
    Stable (fun i _ => (cox R).act (x i)) fun s => coxTopSubspace R (w + ∑ i ∈ s, v i) ⊓ J (j + ∑ i ∈ s, r i) :=
  ⟨fun _ _ _ _ _ => (Commute.all ..).map _, fun _ n m => by
    simp only [sum_insert n, add_comm (v _), add_comm (r _), ← add_assoc]; exact ⟨cox_acts_scalarSections (h _).1 m.1, (h _).mem m.1 m.2⟩⟩

omit [Fintype I] in
theorem idealCoh_exact {B C : ℕ → R.pi.Sub} {v : I → _} {r : I → _} {x : I → _} (a : ∀ i, Raises J (v i) (r i) (x i)) (b : ∀ i, Raises B (v i) (r i) (x i)) (c : ∀ i, Raises C (v i) (r i) (x i))
    (l : B ≤ C) (m : C ≤ J) (w j k) : idealCoh C B v r x w j k ≤ idealCoh J B v r x w j k + idealCoh J C v r x w j (k - 1) ∧
      idealCoh J C v r x w j k ≤ idealCoh J B v r x w j k + idealCoh C B v r x w j (k + 1) := by
  simpa only [Pi.inf_def, ← inf_inf_distrib_left, inf_of_le_right (m _), idealCoh] using
    (multiCubeCohomologyDim_exact 1 (stable_of_raises a w j) (stable_of_raises b w j) (stable_of_raises c w j) (fun _ => inf_le_inf_left _ (l _)) k).2

omit [Fintype I] in
theorem idealCoh_eq {v : I → _} {r : I → _} {x : I → _} (a : ∀ i, Raises J (v i) (r i) (x i)) (b : IsIdeal B) (w j k) : idealCoh J (fun _ => B) v r x w j k =
    cubeCohomologyDim (fun i => (cox R).act (x i)) (fun s => coxTopSubspace R (w + ∑ i ∈ s, v i) ⊓ J (j + ∑ i ∈ s, r i)) (fun _ => B) k := by
  have c : IsCube (fun i => (cox R).act (x i)) fun _ => B := ⟨fun _ _ => (Commute.all ..).map _, fun _ => b.mem _⟩
  rw [multiCubeCohomologyDim_one ⟨c.comm, (stable_of_raises a w j).mem 0⟩ c]
  exact multiCubeCohomologyDim_congr (f := fun _ => .id) (stable_of_raises a w j) c.stable
    (fun _ => ⟨id, fun m => (and_iff_right m.1).symm, fun v m => ⟨v, m, by simp⟩⟩) (by simp) k

set_option maxHeartbeats 800000 in
theorem eventually_index (h n : ℕ) (c : (Option I → ℕ) → ℝ) {ε : ℝ} (ε₀ : 0 < ε) : ∃ (L : ℕ) (δ : ℝ), 0 < δ ∧ ∀ {V : Type} [Fintype V] [DecidableEq V]
    {R : Minors.Roots K V} {J : Fin 2 → ℕ → R.pi.Sub} {v : Option I → V → Width} {r : Option I → ℕ} {q : Option I → Fin (h + 1) → functions σ V}
    {w : V → Width} {U : ℝ≥0∞}, (∀ a j, IsIdeal (J a j)) →
      (∀ a i c, Raises (J a) (v i) (r i) (q i c)) → (∀ d ≤ fun _ => L, letI w := w + ∑ i, d i • v i; letI j := ∑ i, d i * r i
        quot (coxTopSubspace R w) (J 1 j) ≤ .ofReal (c d) * U ∧ ∀ i, (∀ k, d (some k) + i.elim 0 (fun _ => n) ≤ d none + 1) → ∀ k < (Fintype.card I : ℤ),
          idealCoh (J 0) (J 1) (fun _ => v i) (fun _ => r i) (q i) w j k ≤ .ofReal δ * U) →
      ∃ x : I → functions σ V, (∀ i : I, x i ∈ Submodule.span (cox R).k (.range (q i)) ∧ ∀ t : Finset I, letI A := coxTopSubspace R (w + ∑ i ∈ t, v i)
        (∀ s ∈ A, (cox R).act (q i 0) s = 0 → s = 0) → ∀ s ∈ A, (cox R).act (x i) s = 0 → s = 0) ∧
          ∀ k < Fintype.card I, idealCoh (J 0) (J 1) (v <| some ·) (r <| some ·) x w 0 k ≤ .ofReal ε * U := by
  let W (n : ℕ) : Set (Option I → ℤ) := {d | 0 ≤ d ∧ ∀ k, d (some k) + n ≤ d none + 1}
  obtain ⟨L, δ, δ₀, key⟩ := eventually_deep (K := K) (h := h + 1) (fun d => c (d · |>.toNat)) (W := W 0) (W' := W n)
    (fun w m => ⟨m.1, fun l => ⟨add_nonneg m.1 (nsmul_nonneg (dir_nonneg _) l), fun k => by have := m.2 k; simp [dir]; omega⟩⟩)
    (fun w p => (eventually_all.2 fun k => tendsto_natCast_atTop_atTop.eventually_ge_atTop (w (some k) + n - w none)).mono fun l k => by
      constructor <;> exact ⟨add_nonneg p (nsmul_nonneg (dir_nonneg _) l), fun i => by have := k i; simp [dir]; omega⟩)
    (fun s => ⟨sum_nonneg fun _ _ => dir_nonneg _, fun k => by simp [dir, Pi.single_apply]; split <;> simp⟩) (ENNReal.ofReal_pos.2 ε₀)
  refine ⟨L.sup fun d => univ.sup (d · |>.toNat), δ, δ₀, fun {V _ _ R J v r q w U} ideal raises good => ?_⟩
  let ω := Fintype.linearCombination ℤ v
  let ι := Fintype.linearCombination ℤ fun i => (r i : ℤ)
  have hω (i) : ω (dir i) = v i := by simp [ω, dir]
  have hι (i) : ι (dir i) = r i := by simp [ι, dir]
  have nat (d : Option I → ℕ) : ω (d ·) = ∑ i, d i • v i ∧ ι (d ·) = (∑ i, d i * r i : ℕ) := by simp [ω, ι, Fintype.linearCombination_apply]
  have pos {d} (p : 0 ≤ d) : 0 ≤ ι d := sum_nonneg fun i _ => mul_nonneg (p i) (by simp)
  clear_value ω ι
  let C : Cox K R.pi.Fun (Option I → ℤ) := { cox R with
    Deg d f := 0 ≤ d ∧ ∀ a, Raises (J a) (ω d) (ι d).toNat f
    IsNet _ _ := False
    nonneg := And.left
    one := ⟨le_rfl, fun a => by rw [map_zero, map_zero]; exact raises_zero (ideal a) (cox R).one⟩
    mul a b := ⟨add_nonneg a.1 b.1, fun c => by rw [map_add, map_add, Int.toNat_add (pos a.1) (pos b.1)]; exact (a.2 c).mul (b.2 c)⟩
    net := nofun
    const t := ⟨le_rfl, fun a => by rw [map_zero, map_zero]; exact raises_zero (ideal a) (.const t)⟩ }
  let A (J : ℕ → R.pi.Sub) (d : Option I → ℤ) := if 0 ≤ ι d then coxTopSubspace R (w + ω d) ⊓ J (ι d).toNat else ⊥
  have lA {J d} : A J d ≤ coxTopSubspace R (w + ω d) := by simp only [A]; split <;> simp
  have acts {J} (k : ∀ d f, C.Deg d f → Raises J (ω d) (ι d).toNat f) : C.Acts (A J) := fun d f e s deg m => by
    by_cases p : 0 ≤ ι e
    swap; rw [show s = 0 by simpa [A, p] using m, map_zero]; exact zero_mem _
    simp only [A, map_add, p, add_nonneg p (pos deg.1), ite_true, Int.toNat_add p (pos deg.1), ← add_assoc] at m ⊢
    exact ⟨cox_acts_scalarSections (k d f deg).1 m.1, (k d f deg).mem m.1 m.2⟩
  have zero : SteinbergRankThree.Lam.Full (⊥ : R.pi.Sub) := SteinbergRankThree.Lam.Full.ker (J := R.pi.toJets) .id
  have mod {J B} (a : C.Acts (A J)) (b : C.Acts B) (f : ∀ d, SteinbergRankThree.Lam.Full (B d)) : C.IsMod ⟨A J, B, ∅⟩ :=
    ⟨a, b, f, fun _ => dim_ne_top_of_le (dim_scalarSections_ne_top _) lA, fun m => act_one (lA m)⟩
  have N := mod (acts fun _ _ d => d.2 0) (acts fun _ _ d => d.2 1) fun d => by simp only [A]; split; exacts [(full_scalarSections _).inf (ideal ..).full, zero]
  have deg (i) (f) (m : f ∈ Submodule.span C.k (.range (q i))) : C.Deg (dir i) f := ⟨dir_nonneg i, fun a => by
    rw [hω, hι]; exact raises_span (ideal a) (raises a i 0).1.1 (Set.forall_mem_range.2 (raises a i)) f m⟩
  obtain ⟨x, k⟩ := exists_deep N (mod (J := ⊤) (B := ⊥) (acts fun _ _ d => ⟨(d.2 0).1, by simp⟩) (by simp +contextual [Cox.Acts]) fun _ => zero) (deg <| some ·)
  have eA (J) (d : Option I → ℕ) {T : Type} (s : Finset T) (e : T → _) :
      A J ((fun i => (d i : ℤ)) + ∑ i ∈ s, dir (e i)) = coxTopSubspace R (w + ∑ i, d i • v i + ∑ i ∈ s, v (e i)) ⊓ J (∑ i, d i * r i + ∑ i ∈ s, r (e i)) := by
    simp only [A, map_add, map_sum, hω, hι, nat, ← Nat.cast_sum, ← Nat.cast_add, Int.natCast_nonneg, ite_true, Int.toNat_natCast, add_assoc]
  have e₀ (J) (s : Finset I) : A J (∑ i ∈ s, dir (some i)) = coxTopSubspace R (w + ∑ i ∈ s, v i) ⊓ J (∑ i ∈ s, r i) := by simpa [← Pi.zero_def] using eA J 0 s some
  replace good (d : Option I → ℕ) (m : (d · : _ → ℤ) ∈ L) := good d fun i => le_sup_of_le m (le_sup_of_le (mem_univ i) le_rfl)
  refine ⟨x, fun i => ⟨(k i).1, fun t inj s m z => ?_⟩, fun j l => (ENNReal.div_le_iff_le_mul (.inr (by simp)) (.inr (by simpa))).1 ?_⟩
  · have l := ((k i).2 0 (∑ i ∈ t, dir (some i))).1
    simp only [Cox.kerDim, e₀] at l
    exact zero (bot_unique (l.trans_eq (quot_eq_zero fun s m => inj s m.1.1 m.2))) ⟨⟨m, trivial⟩, z⟩
  refine le_trans (by simp only [Cox.coh, idealCoh, zero_add, e₀]; rfl) (key ⟨U, N, fun i c => deg i _ (Submodule.subset_span ⟨c, rfl⟩), fun i => deg _ _ (k i).1,
    fun i t c j w => ((k i).2 c w).2 t j⟩ (fun d m p => ?_) (fun d m i p j l => ?_) j l)
  · lift d to Option I → ℕ using p
    refine le_trans ?_ (good d m).1
    simp only [A, nat, Int.natCast_nonneg, ite_true, Int.toNat_natCast]
    exact (quot_mono inf_le_left le_rfl).trans (quot_le_of_inf le_rfl)
  replace p : d ∈ W (i.elim 0 fun _ => n) := by cases i <;> exact p
  lift d to Option I → ℕ using p.1
  simp only [Cox.coh, eA]
  exact (good d m).2 i (fun k => Int.ofNat_le.1 (p.2 k)) j l

end SteinbergForms.Scalar
