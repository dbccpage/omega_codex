import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.RankComparison.FixedAxes
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.RankComparison.KoszulMapRanks
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.RankComparison.GridApproximation

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Robustness.Compare

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit RamanujanBound Filter Topology Diagonal Diagonal.PartialClassEmbedding
open scoped ENNReal NNReal

local notation "𝔤" => Grand.ParametrisedFamilies.gauge _

namespace Ray

variable {R V : Type} [Ring R] [BigLength R] [AddCommGroup V] [Module R V] {r K m : ℕ} {x y : Fin (r + 1) → Module.End R V} {M N : Ray R V} {η : ℝ≥0∞}

variable (M x K η) in
def IsRegular : Prop := ∀ k ≤ K, ∀ q ≤ r + 1, M.homology x q (k + q) ≤ η

def changeCostConstant (r m : ℕ) : ℕ := (r + 2) ^ m * Hodge.axesCostRecursionConstant r m (r + 2)

theorem IsRegular.change {s} (h : M.IsRegular (K + (r + 3) * (m + 3)) x η) (u : M.Acts x) (v : M.Acts y) (comm : ∀ i j, Commute (x i) (y j)) (map : s ∈ M.maps N 0)
    (past : ∀ i, Commute s (y i)) (next : N.Acts y) (mem : ∀ f ∈ monomials x m, s * f ∈ ideal y M N m)
    (inv : ∀ n ≤ K + (r + 3) * (m + 3), 𝔤 (M.top n ⊓ (N.bot n).comap s) (M.bot n) ≤ η ∧ 𝔤 (N.top n) ((M.top n).map s ⊔ N.bot n) ≤ η) : M.IsRegular K y (changeCostConstant r m * η) := by
  refine fun c _ p l => (homology_le M N (η := η) ?_ map past (next.mem · · |>.2) mem (fun k q _ => ?_) fun n ⟨a, b⟩ => ?_).trans
    (by grw [Hodge.axesCostRecursionConstant_mono r m (show p + 1 ≤ r + 2 by lia)]; simp [changeCostConstant, mul_assoc])
  · rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
    exacts [⟨u.2 i, by rintro _ (⟨j, rfl⟩ | ⟨j, rfl⟩); exacts [u.1 i j, comm i j]⟩, ⟨v.2 i, by rintro _ (⟨j, rfl⟩ | ⟨j, rfl⟩); exacts [(comm j i).symm, v.1 i j]⟩]
  · obtain small | large := le_or_gt q (r + 1); · exact h (c + k) (by nlinarith) q small
    have : IsEmpty (Hodge.Idx r q) := ⟨fun T => by have := T.1.card_le_univ; have := T.2; simp at *; omega⟩
    exact (Gauge.eq_zero _ (Subsingleton.elim _ _).le).trans_le bot_le
  lift n to ℕ using by lia
  exact inv n (by zify at l ⊢; nlinarith)

end Ray

variable {P ι : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {A : Native X} {p : P → ℝ} {G N : ℝ → A.Sub} {a b c t : ℝ} {η : ℝ≥0∞}

local notation "𝔽" => X.self.Fn

namespace Within

variable {ε : ℝ} {U U' W W' : A.Sub}

theorem mono (u : U' ≤ U) (w : 𝔤 W W' = 0) : Within A ε η U W → Within A ε η U' W' := Exists.imp fun x => .imp_right fun l => by
  grw [u, Gauge.triangle _ U (W ⊔ (A.y x).range), l, Gauge.sup_sup, w]; simp

theorem iSup [Fintype ι] {U : ι → A.Sub} (h : ∀ i, Within A ε η (U i) W) : Within A (Fintype.card ι * ε) (Fintype.card ι * η) (⨆ i, U i) W := by
  suffices ∀ s : Finset ι, Within A (s.card * ε) (s.card * η) (s.sup U) W by simpa [Finset.sup_univ_eq_iSup] using this .univ
  refine Finset.cons_induction ⟨0, by simp⟩ fun i s _ ⟨v, a, b⟩ => ?_
  obtain ⟨w, c, e⟩ := h i
  obtain ⟨x, f, g, l⟩ := exists_dvd_both v w
  rw [Finset.card_cons, Finset.sup_cons, sup_comm, Nat.cast_succ, Nat.cast_succ, add_one_mul, add_one_mul]
  exact ⟨x, by linarith, (Gauge.sup_le_add ..).trans (add_le_add (by grw [← range_le_of_dvd A.y f, b]) (by grw [← range_le_of_dvd A.y g, e]))⟩

end Within

variable (A p G) in
def Climbs : Prop := ∀ ⦃t a b : ℝ⦄ ⦃s⦄, s ∈ X.self.secs (t • p) → 0 ≤ t → t + a ≤ b → G a ≤ (G b).comap (A.y s)

theorem Climbs.mono (h : Climbs A p G) : Monotone G := fun a _ le => by
  simpa [Module.End.one_eq_id] using h (t := 0) (s := 1) ⟨1, X.self.all.one (by simp), map_one X.self.fn⟩ le_rfl ((zero_add a).trans_le le)

theorem Climbs.near (h : Climbs A p G) {u : 𝔽ˣ} (m : u.1 ∈ X.self.secs (t • p)) (pos : 0 ≤ t) (le : t + a ≤ b) (fin : 𝔤 (G a) ⊥ ≠ ∞) (l : 𝔤 (G b) (G a) ≤ η) :
    𝔤 ((G a).map (A.y u)) (G b) ≤ η ∧ 𝔤 (G b) ((G a).map (A.y u)) ≤ η := by
  have sub := Submodule.map_le_iff_le_comap.2 (h m pos le)
  have e := (Gauge.add_of_le 𝔤 sub bot_le).trans (Gauge.add_of_le _ (h.mono (a := a) (by linarith)) bot_le).symm
  rw [Gauge.map_bot, LinearMap.ker_eq_bot.2 ((Module.End.isUnit_iff _).1 (u.isUnit.map A.y)).1] at e
  exact ⟨(Gauge.eq_zero _ sub).trans_le bot_le, (ENNReal.le_of_add_le_add_right fin e.le).trans l⟩

variable (G N c) in
def rowsFrom : Ray A.R A.N := ⟨fun n => if 0 ≤ n then G (c + n) else ⊥, fun n => if 0 ≤ n then N (c + n) else ⊥⟩

theorem Climbs.maps (g : Climbs A p G) (h : Climbs A p N) {s} {n : ℕ} (m : s ∈ X.self.secs (t • p)) (pos : 0 ≤ t) (le : t + a ≤ b + n) : A.y s ∈ (rowsFrom G N a).maps (rowsFrom G N b) n := fun k => by
  by_cases z : 0 ≤ k; swap; · simp [rowsFrom, z]
  simp only [rowsFrom, z, show 0 ≤ k + n by lia, ite_true]
  exact ⟨g m pos (by push_cast; linarith), h m pos (by push_cast; linarith)⟩

theorem Climbs.acts (g : Climbs A p G) (h : Climbs A p N) {x : Fin (d + 1) → 𝔽} (m : ∀ i, x i ∈ X.self.secs p) (comm : ∀ i j, Commute (x i) (x j)) : (rowsFrom G N c).Acts (A.y <| x ·) :=
  ⟨(comm · · |>.map _), fun i => g.maps h (n := 1) ((one_smul ℝ p).symm ▸ m i) zero_le_one (by simp [add_comm])⟩

theorem exists_monomial {x : Fin (d + 1) → 𝔽} (m : ∀ i, x i ∈ X.self.secs p) : ∀ {n f}, f ∈ Ray.monomials (A.y <| x ·) n →
    ∃ s ∈ X.self.secs (n • p), (∀ t, (∀ i, Commute (x i) t) → Commute s t) ∧ A.y s = f
  | 0, _, e => ⟨1, ⟨1, X.self.all.one (by simp), map_one X.self.fn⟩, by simp, (map_one _).trans e.symm⟩
  | n + 1, _, ⟨_, k, i, _, e⟩ => let ⟨s, a, b, c⟩ := exists_monomial m k
    ⟨s * x i, succ_nsmul p n ▸ Model.Over.mul_mem_sections_add a (m i), fun t h => (b t h).mul_left (h i), by rwa [map_mul, c]⟩

structure Generate (p : P → ℝ) (x : Fin (d + 1) → 𝔽) : Prop where
  central (i s) : Commute (x i) s
  mem (i) : x i ∈ X.self.secs p
  spans : ∀ s ∈ X.self.secs ((d + 1) • p), ∃ b : _ → 𝔽, (∀ i, b i ∈ X.self.secs ((d : ℝ) • p)) ∧ ∑ i, b i * x i = s

variable {x y : Fin (d + 1) → X.self.Fn} {K : ℕ} {θ : X.self.Fn →+* X.self.Fn}

theorem IsFlag.map {F L : Type} [Ring F] [Ring L] {n} {e : ℕ → F} (h : IsFlag n e) (f : F →+* L) : IsFlag n (f <| e ·) :=
  ⟨by rw [h.1, map_zero], by rw [h.2, map_one], fun _ _ => by rw [← map_mul, h.3]⟩

variable (θ) in
structure IsTwist : Prop where
  exact (D : P → ℝ) : ∀ s ∈ X.self.secs D, θ s ∈ X.self.secs D
  flag : ∃ (n : ℕ) (e : ℕ → X.self.C), IsFlag n e ∧ ∀ i s, od (emb _ _ (e (i + 1))) * (θ s - ev s) * (1 - od (emb _ _ (e i))) = 0

namespace Generate

variable (k : Generate p x) (g : Climbs A p G) (h : Climbs A p N)
include k g h

theorem twist (u : IsTwist θ) (fin : ∀ a, 𝔤 (G a) ⊥ ≠ ∞) (reg : (rowsFrom G N c).IsRegular K (A.y <| x ·) η) :
    (rowsFrom G N c).IsRegular K (fun i => A.y (θ (ev (x i)))) η := by
  obtain ⟨n, e, flag, tri⟩ := u.flag
  simp only [show ∀ i, ev (x i) = x i from fun i => move_central (k.central i) _]
  refine fun a l q o => le_trans ((g.acts h k.mem fun i _ => k.central i _).le_of_flag (g.acts h (u.exact _ _ <| k.mem ·) fun i _ => (k.central i _).map _)
    (by dsimp only [rowsFrom]; split; exacts [fin _, by rw [Gauge.self]; simp]) (flag.map (A.y.comp (.comp od (emb X.self.C 𝔽).toRingHom)))
    (fun i => g.maps h (n := 0) (Model.Over.move_mem_sections_of_mem _ ((zero_smul ℝ p).symm ▸ Model.Over.emb_const_mem_sections _)) le_rfl (by simp))
    (fun _ j => (k.central j _).symm.map A.y) fun i j v (z : A.y (od (emb _ _ _)) v = 0) => ?_) (reg a l q o)
  simpa [z, sub_eq_zero, show ev (x j) = x j from move_central (k.central j) _, -moveHom_apply] using congr(A.y $(tri i (x j)) v)

theorem back (m : ∀ i, y i ∈ X.self.secs p) (comm : ∀ i j, Commute (y i) (y j)) (reg : (rowsFrom G N c).IsRegular (K + (d + 3) * (d + 1 + 3)) (A.y <| y ·) η) :
    (rowsFrom G N c).IsRegular K (A.y <| x ·) (Ray.changeCostConstant d (d + 1) * η) := by
  have acts := g.acts (c := c) h k.mem fun i _ => k.central i _
  refine reg.change (s := 1) (g.acts h m comm) acts (fun _ j => (k.central j _).symm.map _) (fun _ => by simp [Module.End.one_eq_id]) (by simp) acts (fun f o => ?_)
    fun _ _ => ⟨(Gauge.eq_zero _ inf_le_right).trans_le bot_le, (Gauge.eq_zero _ (le_sup_of_le_left (Submodule.map_id _).ge)).trans_le bot_le⟩
  obtain ⟨s, n, -, rfl⟩ := exists_monomial m o
  obtain ⟨b, mem, rfl⟩ := k.spans s n
  rw [one_mul, map_sum]
  exact sum_mem fun i _ => AddSubgroup.subset_closure ⟨_, by simpa using g.maps h (n := d) (mem i) d.cast_nonneg (add_comm _ c).le, fun j => (k.central j _).symm.map _, i, (map_mul ..).symm⟩

theorem trade {σ} (axes : AreAxes p t σ y) (pos : 0 ≤ t) (fin : ∀ a, 𝔤 (G a) ⊥ ≠ ∞ ∧ 𝔤 (N a) ⊥ ≠ ∞) (reg : (rowsFrom G N c).IsRegular (K + (d + 3) * (d + 1 + 3)) (A.y <| x ·) η)
    (steady : ∀ n ≤ K + (d + 3) * (d + 1 + 3), 𝔤 (G (c + t + n)) (G (c + n)) ≤ η ∧ 𝔤 (N (c + t + n)) (N (c + n)) ≤ η) :
    (rowsFrom G N c).IsRegular K (fun i => A.y (σ * y i)) (Ray.changeCostConstant d (d + 1) * η) := by
  have comm {s} (c : Commute s σ) (i) := c.mul_right (axes.central i s).symm
  have acts {c} := g.acts (c := c) h axes.mem fun i => comm (.mul_left rfl (axes.central i _))
  obtain ⟨s, mem, past, spans⟩ := axes.spans
  refine reg.change (N := rowsFrom G N (c + t)) (g.acts h k.mem fun i _ => k.central i _) acts (fun i _ => (k.central i _).map _) (g.maps h (n := 0) mem pos (by simp [add_comm]))
    (comm past · |>.map _) acts (fun f o => ?_) fun n l => ?_
  · obtain ⟨w, n, central, rfl⟩ := exists_monomial k.mem o
    obtain ⟨b, mem, e⟩ := spans w n fun t => central t (k.central · t)
    rw [← map_mul, ← e, map_sum]
    exact sum_mem fun i _ => AddSubgroup.subset_closure ⟨_, by simpa using g.maps (a := c) (b := c + t) h (n := d) (mem i).1 (by positivity) (by linarith),
      (comm (mem i).2 · |>.map _), i, (map_mul ..).symm⟩
  simp only [rowsFrom, Nat.cast_nonneg, ite_true, Int.cast_natCast]
  refine ⟨?_, (Gauge.anti_right _ le_sup_left).trans (g.near mem pos (by linarith) (fin _).1 (steady n l).1).2⟩
  rw [← Gauge.map_eq _ ((Module.End.isUnit_iff _).1 (s.isUnit.map A.y)).1]
  exact (Gauge.mono_left _ (Submodule.map_le_iff_le_comap.2 inf_le_right)).trans (h.near mem pos (by linarith) (fin _).2 (steady n l).2).2

end Generate

set_option maxHeartbeats 600000 in
theorem AreAxes.cross {σ : 𝔽ˣ} {κ e r : ℝ} {m : ℝ≥0} {N : Bool → ℝ → A.Sub} {Z : ℕ → A.Sub} {j} (axes : AreAxes p κ σ.1 y) (mem : σ.1 ∈ X.self.secs (e • p)) (pos : 0 ≤ e)
    (room : (K + d + 2 : ℕ) * e ≤ t) (far : c + (K + d + 2 : ℕ) ≤ b) (bound : 𝔤 (G b) ⊥ ≤ m) (share : ENNReal.ofReal r * m ≤ η)
    (steady : ∀ L ∈ insert G (Set.range N), Climbs A p L ∧ (∀ a, 𝔤 (L a) ⊥ ≠ ∞) ∧ ∀ n ≤ K + d + 2, 𝔤 (L (c + n)) (L (c + n - t)) ≤ η)
    (ties : ∀ n ≤ K + d + 2, IsNearIsoToQuotients (G (c + n - t)) (Z n) (N · (c + n - t)) η ∧ Z n ≤ G (b - t) ∧ ∃ U, 𝔤 (Z n) U ≤ η ∧ Within A r η (⨆ i, U.map (A.y (y i))) (Z (n + 1)))
    (reg : (rowsFrom G (N j) c).IsRegular K (fun i => A.y (σ * y i)) η) (k) :
    (rowsFrom G (N k) c).IsRegular K (fun i => A.y (σ * y i)) (η + 3 * (3 * (2 ^ (d + 1) * ((d + 5) * η)))) := by
  have g := steady G (.inl rfl); have h (k) := steady _ (.inr ⟨k, rfl⟩)
  have pow (n : ℕ) : (σ ^ n).1 ∈ X.self.secs ((n * e) • p) := n.rec ⟨1, X.self.all.one (by simp), by simp⟩ fun n ih => by
    simpa [pow_succ, add_one_mul, add_smul] using Model.Over.mul_mem_sections_add ih mem
  have small {n} (l : n ≤ K + d + 2) : n * e ≤ t := by grw [l, room]
  refine fun a x q z => le_trans (Ray.homology_le_add_of_ties (A := (rowsFrom G G c).top) (N := fun n k => (rowsFrom G (N k) c).bot n) (S := fun n => (Z n.toNat).map (A.y (σ ^ n.toNat).1))
    (fun k => g.1.acts (h k).1 axes.mem fun i j => (Commute.mul_left rfl (axes.central i _)).mul_right (axes.central j _).symm) (by dsimp only [rowsFrom]; split; exacts [g.2.1 _, by rw [Gauge.self]; simp])
    (fun n o => ?_) (fun n o => ?_) k j) (add_le_add (reg a x q z) le_rfl) <;> obtain neg | nonneg := lt_or_ge n 0
  · simp [IsNearIsoToQuotients, rowsFrom, neg.not_ge]
  · lift n to ℕ using nonneg
    have l : n ≤ K + d + 2 := by grind
    have near (L m) := (steady L m).1.near (pow n) (by positivity) (by linarith [small l]) ((steady L m).2.1 _) ((steady L m).2.2 n l)
    exact (((ties n l).1.map ((Module.End.isUnit_iff _).1 ((σ ^ n).isUnit.map A.y)).1).near (near G (.inl rfl))
      ⟨(Gauge.eq_zero _ inf_le_left).trans_le bot_le, (Gauge.self ..).trans_le bot_le⟩ fun k => near _ (.inr ⟨k, rfl⟩)).mono (le_self_add (b := d * η).trans_eq (by ring))
  · simp [rowsFrom, neg.not_ge]
  lift n to ℕ using nonneg
  have l : n + 1 ≤ K + d + 2 := by grind
  obtain ⟨-, -, U, large, takes⟩ := ties n (by lia)
  let V := ⨆ i, (U.map (A.y (σ ^ n).1) ⊓ G (c + n)).map (A.y (σ * y i))
  have drop := ((takes.map (σ ^ (n + 1)).1).mono (U' := V) (by
    rw [Submodule.map_iSup]; refine iSup_mono fun i => (Submodule.map_mono inf_le_left).trans_eq ?_
    simp only [← Submodule.map_comp, ← Module.End.mul_eq_comp, ← map_mul, pow_succ', Units.val_mul, (axes.central i _).right_comm]) (Gauge.self ..)).gauge_le
    (fun c => g.1 ((zero_smul ℝ p).symm ▸ Model.Over.emb_const_mem_sections c) le_rfl (zero_add b).le) bound
  rw [Gauge.eq_zero (X := V) (Y := G b) _ (iSup_le fun i => Submodule.map_le_iff_le_comap.2 (inf_le_right.trans (g.1 ((one_smul ℝ p).symm ▸ axes.mem i) zero_le_one
    (by grw [← far, ← l]; push_cast; linarith)))), Gauge.eq_zero (Y := G b) _ (Submodule.map_le_iff_le_comap.2
    ((ties _ l).2.1.trans (g.1 (pow _) (by positivity) (by linarith [small l]))))] at drop
  refine (Gauge.triangle _ _ V _).trans ((add_le_add ((Gauge.iSup_le_sum ..).trans (Finset.sum_le_card_nsmul _ _ η fun i _ => ?_)) drop).trans ?_)
  · exact (Gauge.anti_right _ (le_iSup _ i)).trans ((Gauge.map_le ..).trans ((Gauge.inf_inf ..).trans ((add_le_add ((Gauge.map_le ..).trans large) (Gauge.self ..).le).trans_eq (add_zero _))))
  grw [share]; exact le_self_add (b := 2 * η).trans_eq (by simp; ring)

end FormsAsCovers.Summit.Robustness.Compare
