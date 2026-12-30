import Gln.GaussianModel.FormsAsCovers.SheafTests.DivisorAlgebra.TowerFiltration

noncomputable section
namespace FormsAsCovers.Tests
open Grand Grand.Variety Finset Sec Filter
open RamanujanBound (Koszul.d Koszul.d_d)
open QuaternionForms (Rk)
variable {K P : Type} [GaussianFoundations.Laurent.OpField K] {d : ℕ}

def Space.onSet (Y : Space P) (S : Set P) : Space S :=
  ⟨Y.Convex.map (LinearMap.funLeft ℝ ℝ Subtype.val), by rintro _ _ ⟨u, h, rfl⟩ ⟨v, k, rfl⟩; exact ⟨_, Y.sup_mem h k, rfl⟩⟩

def Filtration.pi {ι : Type} {A : ι → Type} [∀ i, Ring (A i)] {Y : Space P} (F : ∀ i, Filtration Y d (A i)) : Filtration Y d (∀ i, A i) :=
  let cen (x : ∀ i, Subring.center (A i)) : Subring.center (∀ i, A i) :=
    ⟨(x ·), Subring.mem_center_iff.2 fun s => funext fun i => Subring.mem_center_iff.1 (x i).2 (s i)⟩
  { sec D := .pi .univ fun i => (F i).sec D
    one h i _ := (F i).one h
    mul h k i m := (F i).mul (h i m) (k i m)
    X := cen fun i => (F i).X
    mem i _ := (F i).mem
    IsChart L y := ∃ x : ∀ i, Fin (d + 1) → Subring.center (A i), (∀ i, (F i).IsChart L (x i)) ∧ y = fun j => cen (x · j)
    params h := by
      choose x ch m ex using fun i => (F i).params h
      have ev i (c : _ → ∀ i, A i) S : Koszul.d (fun j => cen (x · j)) c S i = Koszul.d (x i) (c · i) S := map_koszul (Pi.evalAddMonoidHom A i) (fun _ _ => rfl) c S
      refine ⟨fun j => cen (x · j), ⟨x, ch, rfl⟩, fun j i _ => m i j, fun Q q c e mc me z => ?_⟩
      choose b f mb mf w using fun i => ex i Q q (c · i) (e · i) (mc · i trivial) (me · i trivial) (funext fun S => (ev i c S).symm.trans congr($z S i))
      exact ⟨fun S => (b · S), fun S => (f · S), fun S i _ => mb i S, fun S i _ => mf i S, funext₂ fun S i => (congrArg (· + _) (ev i _ S)).trans (congrFun (w i) S)⟩
    skoda u v m := by
      choose a ma b mb f mf e using fun i => (F i).skoda u v (m i trivial)
      exact ⟨a, fun i _ => ma i, b, fun i _ => mb i, f, fun i _ => mf i, funext e⟩ }

namespace Tower
variable (T : Tower K d P) (S : Set P)

def secOn (D : S → ℝ) : AddSubgroup T.Ring where
  carrier := {s | ∃ U : P → ℝ, (∀ p : S, U p ≤ D p) ∧ s ∈ T.sec U}
  zero_mem' := ⟨Function.extend (↑) D 0, fun p => (Subtype.val_injective.extend_apply ..).le, zero_mem _⟩
  add_mem' := fun ⟨U, l, h⟩ ⟨V, m, k⟩ => ⟨U ⊔ V, fun p => sup_le (l p) (m p), add_mem (sec_mono le_sup_left h) (sec_mono le_sup_right k)⟩
  neg_mem' := fun ⟨U, l, h⟩ => ⟨U, l, neg_mem h⟩

structure IsFibre (z : P → ℝ) (Z : T.Deg) (X : Subring.center T.Ring) : Prop where
  near : T.Near z Z
  nonneg : 0 ≤ Z
  zero (p : S) : z p = 0
  mem (n) : X.1 n ∈ (T.X n).𝒜 (Z n)
  unit : IsUnit X.1
  sup {n R} : IsPolytope (R - Z n) → (T.X n).Γ (R + Z n) ≤ (T.X n).Γ R ⊔ ((T.X n).Γ R).map ((T.X n).act (X.1 n))
  inf {n R v} : IsPolytope R → v ∈ (T.X n).Γ (R + Z n) → X.1 n • v ∈ (T.X n).Γ (R + Z n) → v ∈ (T.X n).Γ R
  small {U V} : U ∈ T.space.Convex → V ∈ T.space.Convex → (∀ p : S, V p ≤ U p) → ∀ ε > 0, ∃ k : ℕ, T.vol (V ⊔ (U + k • z)) - T.vol (U + k • z) < ε

namespace IsFibre
variable {T S} {z U V : P → ℝ} {Z Q L : T.Deg} {X : Subring.center T.Ring} (h : T.IsFibre S z Z X) {s : T.Ring}
include h

theorem inf_nsmul {n R v} (p : IsPolytope R) (k : ℕ) (m : v ∈ (T.X n).Γ (R + k • Z n)) (x : X.1 n • v ∈ (T.X n).Γ R) : v ∈ (T.X n).Γ R := by
  induction k with
  | zero => rwa [zero_smul, add_zero] at m
  | succ k ih =>
    replace x := (T.X n).Γ_mono (le_add_of_nonneg_right (nsmul_nonneg (h.nonneg n) (k + 1))) x
    rw [succ_nsmul, ← add_assoc] at m x
    exact ih (h.inf (p.add ((T.polytope h.near n).nsmul k)) m x)

theorem sup_nsmul {n R} (p : IsPolytope (R - Z n)) (k : ℕ) : (T.X n).Γ (R + k • Z n) ≤ (T.X n).Γ R ⊔ ((T.X n).Γ (R + k • Z n)).map ((T.X n).act (X.1 n)) := by
  induction k with
  | zero => rw [zero_smul, add_zero]; exact le_sup_left
  | succ k ih =>
    rw [succ_nsmul, ← add_assoc]
    exact (h.sup (add_sub_right_comm R .. ▸ p.add ((T.polytope h.near n).nsmul k))).trans ((sup_le ih le_sup_right).trans
      (sup_le_sup_left (Submodule.map_mono ((T.X n).Γ_mono (le_add_of_nonneg_right (h.nonneg n)))) _))

theorem almost (u : T.Near U Q) (v : T.Near V L) (l : ∀ p : S, V p ≤ U p) {W : T.Sub} (w : ∀ n (k : ℕ), (T.X n).Γ (L n) ⊓ (T.X n).Γ (Q n + k • Z n) ≤ W n) :
    T.Almost (fun n => (T.X n).Γ (L n)) W := ENNReal.tendsto_nhds_zero.2 fun ε p => by
  obtain ⟨δ, -, p, q⟩ := ENNReal.lt_iff_exists_real_btwn.1 p
  obtain ⟨k, e⟩ := h.small ⟨_, u⟩ ⟨_, v⟩ l δ (by simpa using p)
  have b := T.add u (near_nsmul h.near k)
  filter_upwards [(tendsto_Rk (T.sup v b) b le_sup_right).eventually_le_const ((ENNReal.ofReal_le_ofReal e.le).trans_lt q)] with n l
  exact (Rk.anti_right (w n k)).trans ((Rk.self_inf ..).trans_le ((Rk.mono_left ((T.X n).Γ_mono le_sup_left)).trans l))

omit h in
theorem exists_above (u : T.Near U Q) (m : s ∈ T.secOn S (U ·)) : ∃ V L, T.Near V L ∧ Q ≤ L ∧ (∀ p : S, V p ≤ U p) ∧ T.Maps L s := by
  obtain ⟨_, l, rfl | ⟨V, L, v, k, m⟩⟩ := m
  exacts [⟨_, _, u, le_rfl, fun _ => le_rfl, .of_mem fun _ => zero_mem _⟩,
    ⟨_, _, T.sup u v, le_sup_left, fun p => sup_le le_rfl ((k p).trans (l p)), m.mono v (T.sup u v) le_sup_right⟩]

theorem exists_lift {D} : D ∈ (T.space.onSet S).Convex → ∃ U ∈ T.space.Convex, U - z ∈ T.space.Convex ∧ (fun p : S => U p) = D := by
  rintro ⟨U, u, rfl⟩; exact ⟨U + z, T.space.Convex.add_mem u ⟨_, h.near⟩, by simpa using u, funext fun p => by simp [h.zero p]⟩

theorem almost_sup (u : T.Near U Q) (v : T.Near V L) (l : ∀ p : S, V p ≤ U p) (le : Q ≤ L) (w : ∀ n, IsPolytope (Q n - Z n)) :
    T.Almost (fun n => (T.X n).Γ (L n)) fun n => (T.X n).Γ (Q n) ⊔ ((T.X n).Γ (L n)).map ((T.X n).act (X.1 n)) := h.almost u v l fun n k ξ ⟨p, q⟩ => by
  obtain ⟨a, x, _, ⟨b, y, rfl⟩, rfl⟩ := Submodule.mem_sup.1 (h.sup_nsmul (w n) k q)
  exact Submodule.add_mem_sup x ⟨b, h.inf_nsmul (T.polytope v n) k ((T.X n).Γ_mono (add_le_add (le n) le_rfl) y) ((add_mem_cancel_left ((T.X n).Γ_mono (le n) x)).1 p), rfl⟩

theorem onto (u : U - z ∈ T.space.Convex) (m : s ∈ T.secOn S (U ·)) : ∃ a ∈ T.sec U, ∃ b ∈ T.secOn S (U ·), a + X • b = s := by
  obtain ⟨Q, w⟩ := u
  have u := sub_add_cancel U z ▸ T.add w h.near
  obtain ⟨V, L, v, le, l, m⟩ := exists_above u m
  refine (split (s := s) (t := X) u v fun D R r => (m r).trans ?_).imp fun a ⟨p, b, q, e⟩ => ⟨p, b, ⟨V, l, q⟩, e⟩
  have e : Q + Z + R - Z = Q + R := by abel
  have k (n : ℕ) : IsPolytope ((Q + Z + R - Z) n) := by rw [e]; exact T.polytope (T.add w r) n
  have := h.almost_sup (T.add u r) (T.add v r) (fun p => add_le_add (l p) le_rfl) (fun n => add_le_add (le n) le_rfl) k
  exact this

theorem cancel (u : U ∈ T.space.Convex) (m : s ∈ T.secOn S (U ·)) (x : X • s ∈ T.sec U) : s ∈ T.sec U := by
  obtain ⟨Q, u⟩ := u
  obtain ⟨V, L, v, -, l, m⟩ := exists_above u m
  refine (mem_sec u).2 fun D R r => ?_
  let W : T.Sub := fun n => ⨆ k : ℕ, (T.X n).Γ ((Q + R) n + k • Z n)
  refine null_add ((m r).trans (h.almost (W := W) (T.add u r) (T.add v r) (fun p => add_le_add (l p) le_rfl) fun n k => le_iSup_of_le k inf_le_right))
    ((mem_sec u).1 x r) fun n => ?_
  rw [show (X • s) = X.1 * s from rfl]
  dsimp only
  rw [Pi.mul_apply, map_mul_act, Rk.map_left ((T.X n).act (X.1 n))]
  refine le_trans (Rk.anti_right ?_) (Rk.inf_le_add ..)
  rintro ξ ⟨p, q⟩
  obtain ⟨k, p⟩ := (Submodule.mem_iSup_of_directed _ (Monotone.directed_le fun _ _ l =>
    (T.X n).Γ_mono (add_le_add le_rfl (nsmul_le_nsmul_left (h.nonneg n) l)))).1 p
  exact h.inf_nsmul (T.polytope (T.add u r) n) k p q

def filtration [Algebra ℚ K] : Filtration (T.space.onSet S) d T.Ring where
  sec := T.secOn S
  one l := ⟨0, l, one_mem_sec le_rfl⟩
  mul := fun ⟨U, l, a⟩ ⟨V, m, b⟩ => ⟨U + V, fun p => add_le_add (l p) (m p), mul_mem_sec a b⟩
  X := X
  mem := ⟨z, fun p => (h.zero p).le, (mem_sec h.near).2 (.of_mem h.mem)⟩
  IsChart D x := ∃ L, T.whole.IsChart L x ∧ (fun p : S => L p) = D
  params := by
    rintro _ ⟨L, l, rfl⟩
    obtain ⟨x, ch, mx, ex⟩ := T.whole.params l
    refine ⟨x, ⟨L, ch, rfl⟩, fun i => ⟨L, fun _ => le_rfl, mx i⟩, ?_⟩
    intro _ q₀ c e mc me y
    obtain ⟨Q, q, deep, rfl⟩ := h.exists_lift q₀
    have cv (W : Finset (Fin (d + 1))) : Q + #W • L ∈ T.space.Convex := add_mem q (nsmul_mem l _)
    replace ex Q q (c : _ → T.Ring) m (z : Koszul.d x c = 0) : ∃ b : _ → T.Ring, (∀ W, b W ∈ T.sec (Q + #W • L)) ∧ Koszul.d x b = c :=
      let ⟨b, f, m, _, e⟩ := ex Q q c 0 m (fun _ => zero_mem _) (z.trans (smul_zero _).symm)
      ⟨b, m, by rwa [show T.whole.X = 0 from rfl, zero_smul, add_zero] at e⟩
    choose a ma f mf w using fun W => h.onto (U := Q + #W • L) (add_sub_right_comm Q .. ▸ add_mem deep (nsmul_mem l _)) (mc W)
    obtain rfl : a + X • f = c := funext w
    replace y : Koszul.d x a = X • (e - Koszul.d x f) := by rw [smul_sub, ← y, map_add, map_smul, add_sub_cancel_right]
    have mg W : (e - Koszul.d x f) W ∈ T.sec (Q + #W • L) := by
      have k {i} (m : i ∈ W) : L + (Q + #(W.erase i) • L) = Q + #W • L := by rw [← card_erase_add_one m]; module
      refine h.cancel (cv W) (sub_mem (me W) (sum_mem fun i m => zsmul_mem ?_ _)) ?_
      · obtain ⟨V, l, p⟩ := mf (W.erase i)
        exact ⟨_, fun p => k m ▸ add_le_add le_rfl (l p), mul_mem_sec (mx i) p⟩
      · rw [← Pi.smul_apply X, ← y]; exact sum_mem fun i m => zsmul_mem (k m ▸ mul_mem_sec (mx i) (ma _)) _
    obtain ⟨g, mg, dg⟩ := ex Q q _ mg (funext fun W => h.unit.mul_left_cancel (by
      have := congrFun (congrArg (Koszul.d x) y) W
      rw [Koszul.d_d, map_smul] at this
      exact this.symm.trans (mul_zero _).symm))
    obtain ⟨b, mb, db⟩ := ex (z ⊔ 0 + Q) (add_mem ⟨_, T.sup h.near T.zero⟩ q) (a - X • g) (fun W => add_assoc _ Q _ ▸ (T.sec _).sub_mem
      (sec_mono (le_add_of_nonneg_left le_sup_right) (ma W)) (mul_mem_sec (sec_mono le_sup_left ((mem_sec h.near).2 (.of_mem h.mem))) (mg W)))
      (by rw [map_sub, map_smul, dg, y, sub_self])
    exact ⟨b, g + f, fun W => ⟨_, fun p => by simp [h.zero p], mb W⟩, fun W => add_mem ⟨Q + #W • L, fun _ => le_rfl, mg W⟩ (mf W), by rw [db, smul_add]; abel⟩
  skoda := by
    intro _ _ s u₀ v₀ m
    obtain ⟨⟨U, u, p, rfl⟩, V, v, q, rfl⟩ := And.intro (h.exists_lift u₀) (h.exists_lift v₀)
    obtain ⟨t, mt, f, mf, rfl⟩ := h.onto (U := (d + 1) • (U ⊔ V))
      (by rw [succ_nsmul, add_sub_assoc, sup_sub]; exact add_mem (nsmul_mem (T.space.sup_mem u v) d) (T.space.sup_mem p q)) m
    obtain ⟨a, ma, b, mb, _, -, rfl⟩ := T.whole.skoda u v mt
    exact ⟨a, ⟨_, fun _ => le_rfl, ma⟩, b, ⟨_, fun _ => le_rfl, mb⟩, f, mf, by rw [show T.whole.X = 0 from rfl, zero_smul, add_zero]⟩

end IsFibre
end Tower
end FormsAsCovers.Tests
