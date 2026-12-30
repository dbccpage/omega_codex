import Gln.GaussianModel.RankTwo.Lift.TwistedBlock.UnitMultiples
import Gln.GaussianModel.RankTwo.Lift.TwistedBlock.LatticeGluing

noncomputable section

namespace RankTwoForms.Lift.Kit

open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField

variable {K : Lin} [Tensor K] [ValuedField K] {P : Type} {𝒦 : Kit K P} {M Q : Amb K P} {U S : Set Site} {W X : K.Mod Unit} {ν : Numbers}
  {ε a t : ℝ} {k : Bool} {κ : Bool → Bool}

structure Fits (𝒦 : Kit K P) (ν : Numbers) (ε a : ℝ) : Prop where
  division : 𝒦.HasDivision
  matched : 𝒦.HasMatched
  roomy : 𝒦.Roomy (ε ^ 30) ν
  scale : 𝒦.Scale (9 * a ^ 2)
  ε_pos : 0 < ε
  ε_le : 999 * ν.Θ ^ 4 * ε ≤ 1
  ε_eq : ν.ε + ε ^ 12 = ε
  a_eq : ν.n + ν.d + 2 = a
  le_a : ν.d ^ 2 ≤ ε ^ 30 * a
  A_mem : ν.A ∈ Set.Icc a (a ^ 2)

namespace Fits

variable (h : 𝒦.Fits ν ε a)

include h

theorem small (k : ℕ) (l : k ≤ 4 := by norm_num) : 999 * ν.Θ ^ k * ε ≤ 1 := by
  have := h.ε_pos
  exact le_trans (by gcongr; linarith [h.roomy.two_le]) h.ε_le

theorem pow_le (i j : ℕ) (l : j ≤ i := by norm_num) : ε ^ i ≤ ε ^ j := pow_le_pow_of_le_one h.ε_pos.le (by linarith [h.small 0]) l

theorem room : 2 ≤ ν.Θ ∧ 0 < ν.ε ∧ ν.ε ≤ 1 ∧ 9 * ν.Θ ≤ ν.d ∧ ν.d ≤ ν.n ∧ ν.n + ν.d + 2 = a ∧ a ≤ ν.A ∧ ν.A ≤ a ^ 2 ∧ 9 * a ^ 2 ≤ 𝒦.H := by
  obtain ⟨a, b, c, d, e, -⟩ := h.roomy.toOrdered.bounds
  exact ⟨a, b, c, d, e, h.a_eq, h.A_mem.1, h.A_mem.2, h.scale.le_H⟩

theorem le_mul (k : ℕ) (l : k ≤ 30 := by norm_num) : 99 ≤ ε ^ k * a := by
  have := h.room
  have := mul_le_mul_of_nonneg_right (h.pow_le 30 k l) (show 0 ≤ a by degs)
  nlinarith only [this, h.le_a, show 18 ≤ ν.d by degs]

theorem isMatrix {w} (G : 𝒦.Cut k ν.A w) (hw : w ∈ Set.Icc 1 ν.A := by degs) : G.Q.IsMatrix G.V (ν.A / w) :=
  G.isMatrix hw (by degs [h.room]) (by linarith [h.scale.tiny 2])

theorem narrow (b : ∀ j, 𝒦.Branch ν.Θ (ε ^ 30) (9 * a ^ 2) t j (κ j) M U X) (deg : ∀ i, M.deg i = ν.ε + ν.n + ν.d) (ht : t ∈ Set.Icc 0 a := by degs)
    (size : M.size ≤ 3 * a := by degs) (late : 𝒦.Late M := by amb) (gen : M.gen = 2 := by degs) (sub : M.sites ⊆ U := by sites)
    (c : U.Countable := by amb) (lies : Lies U X := by sites) (x : X ≤ M.source := by amb) :
    𝒦.Narrow ν.Θ (t + ε ^ 12) a (ε ^ 12) (2 * a ^ 2) κ M U X := by
  have := h.room
  have a0 : 0 < a := by degs
  refine narrow_of_branch b h.division h.scale (by degs) h.roomy.e_mem ht.1 ⟨?_, by simpa using h.pow_le 12 0⟩ (by linarith only [h.le_mul 30]) ?_
    (fun i => by degs [deg i]) (by degs) late gen sub c lies x
  · exact (inv_anti₀ a0 (by degs)).trans ((inv_le_iff_one_le_mul₀ a0).2 (by linarith only [h.le_mul 12]))
  · linarith only [mul_le_mul_of_nonneg_right (h.small 2) (pow_pos h.ε_pos 29).le, h.pow_le 29 24, pow_pos h.ε_pos 24]

theorem thinning (T : 𝒦.Thinning ν k M S X) (v : M.Valid := by amb) (sub : M.sites ⊆ S := by sites) (lies : Lies S X := by sites)
    (x : X ≤ M.source := by amb) : T.G.Q.IsConst ∧ Disjoint S T.G.Q.sites ∧ S ∪ T.G.Q.sites ⊆ T.S ∧ Lies T.S T.W ∧ T.W ≤ (M * T.G.Q).source ∧
    T.W ≤ (M * T.G.V).source ∧ (M * T.G.V).share 𝒦.w ν.Θ T.W ≤ 𝒦.η := by
  have := h.room
  obtain ⟨q, _, _, _, -⟩ := h.isMatrix T.G
  have d := T.disjoint
  exact ⟨q, d, T.subset, T.lies, T.solves.le.trans (by amb), T.solves.le.trans (by amb), by simpa using T.solves.share_le⟩

theorem le_dim_thinning (T : 𝒦.Thinning ν k M S X) (eqs : 𝒦.dim (M * T.G.V) ν.Θ (X * T.G.V.source) ≤ ν.A * (a * ν.Θ * (𝒦.page !k).mass + 8 * ν.Θ * ν.d))
    (late : 𝒦.Late M := by amb) (size : M.size ≤ 3 * a := by degs) (sub : M.sites ⊆ S := by sites) (lies : Lies S X := by sites)
    (x : X ≤ M.source := by amb) : 𝒦.dim M ν.Θ X ≤ 𝒦.dim (M * T.G.Q) ν.Θ T.W + ν.d * (a * ν.Θ * (𝒦.page !k).mass + 8 * ν.Θ * ν.d) + 1 := by
  have := h.room
  have m := h.isMatrix T.G
  have := T.disjoint
  have := T.G.rod
  have := T.G.size_le
  have := m.pos
  have : 0 < ν.A := by degs
  grw [T.solves.le_dim m, eqs]
  exact add_le_add (by field_simp; rfl) (by linarith only [h.scale.tiny 2])

theorem equations (n : 𝒦.Narrow ν.Θ (ν.ε + ν.d + ε ^ 12) a (ε ^ 12) (2 * a ^ 2) not M U W) (G : 𝒦.Cut k ν.A ν.d) (Q : Amb K P)
    (x : X ≤ W * Q.source) (q : Q.IsConst := by amb) (v : M.Valid := by amb) (w : W ≤ M.source := by amb) (sub : M.sites ⊆ U := by sites)
    (lies : Lies U W := by sites) (d : Disjoint U Q.sites := by sites) (d' : Disjoint (U ∪ Q.sites) G.V.sites := by sites)
    (o : Lies G.V.sitesᶜ X := by sites) : 𝒦.dim (M * Q * G.V) ν.Θ (X * G.V.source) ≤ ν.A * (a * ν.Θ * (𝒦.page !k).mass + 8 * ν.Θ * ν.d) := by
  have room := h.room
  have := G.rod
  have := G.size_le
  have y : X * G.V.source ≤ (Q * G.V).source * W := by rw [mul_comm _ W, Amb.mul_source, ← mul_assoc]; gcongr
  have y' : X * G.V.source ≤ (Q * G.V * M).source := y.trans (by amb)
  have key := n _ ν.Θ _ .of_gen (by sites) (by degs) (by degs) y
  have sum (f : Bool → ℝ) : ∑ j, f j = f k + f !k := by cases k <;> simp [add_comm]
  simp only [sum, Bool.not_not, Amb.mul_deg, q.deg, G.deg, G.deg', Amb.mul_tot, q.tot, G.rod.tot, zero_add, add_zero] at key
  have : 0 < a := by degs
  have : 0 < ν.A := by degs
  have : 0 < ν.d := by degs
  have : 0 < ν.Θ := by degs
  have := room.2.1
  have := (𝒦.page k).mass_nonneg
  have := (𝒦.page !k).mass_nonneg
  have ζ : ε ^ 12 ≤ 1 := by simpa using h.pow_le 12 0
  grw [(Q * G.V * M).share_le _ ν.Θ _ (l := y'), (Q * G.V * M).share_le _ ν.Θ _ (l := y'), show ν.ε + ν.d + ε ^ 12 ≤ 2 * ν.d by degs, 𝒦.mass_le k,
    show ε ^ 12 ≤ ν.Θ * ν.d from ζ.trans (one_le_mul_of_one_le_of_one_le (by degs) (by degs))] at key
  rw [mul_assoc M, mul_comm M]
  linarith only [key, mul_le_mul_of_nonneg_right h.A_mem.1 (show 0 ≤ ν.Θ * ν.d by positivity),
    mul_le_mul_of_nonneg_left (𝒦.mass_le !k) (show 0 ≤ a * ν.Θ * ν.d by positivity)]

variable (r : 𝒦.TwistedBlockData ν)

theorem multiples (k) : 𝒦.Multiples ν (ε ^ 30) k (r.p.amb r.N) r.S (r.p.multiples r.N k) :=
  r.multiples (h.matched h.roomy r.p)
    (h.isMatrix r.p.G (by degs [h.room, h.roomy.m_le, show 0 ≤ ν.m by rw [Numbers.m, Numbers.θ]; positivity])).const k

theorem lattice_le_source_and_liesInModPow : r.W ≤ (r.p.amb r.N).source ∧ ∀ j, 𝒦.LiesInModPowOnPage ν.Θ j (r.p.amb r.N) (r.p.multiples r.N !j) r.W := by
  obtain ⟨_, -, -, -, a⟩ := (h.multiples r true).facts
  obtain ⟨l, ⟨R, hR, s, l'⟩, -⟩ := r.solves
  simp only [mul_one, Amb.one_source] at l hR s
  have i (j) := (r.vanishing j).le
  refine ⟨l.trans (sup_le a (i _)), Bool.forall_bool.2 ⟨⟨_, i _, by linarith [(r.vanishing false).sound, 𝒦.η_pos], l⟩, _, sup_le (i true) hR, ?_,
    by rwa [← sup_assoc]⟩⟩
  linarith [(r.vanishing true).sound, (r.p.amb r.N).share_sup_le (𝒦.page true) ν.Θ (r.I true) R, 𝒦.proportion_part_le true (r.p.amb r.N) ν.Θ R]

theorem le_dim_glued : 2 * (ν.Θ * (ν.ε + ν.d) * (ν.ε + ν.n)) ≤
    𝒦.dim (r.p.amb r.N) ν.Θ r.W + a * (ν.ε + ν.d + ε ^ 12) * ν.Θ + ε ^ 12 * a + 2 * (3 * ν.Θ ^ 2 * ν.d + 4 * ν.Θ * ε ^ 30 * a) + 5 := by
  have room := h.room
  have mul := h.multiples r
  have : 0 < ν.Θ := by degs
  have tot : r.N.tot ≤ 2 := by degs [r.deg true, r.deg false]
  have near (i) := ((h.matched h.roomy r.p).near i r.late (by simp [r.gen]) (by linarith [show (r.N.count : ℝ) ≤ 9 from mod_cast r.count])
    r.disjoint).trans (show _ ≤ 3 * ν.Θ ^ 2 * ν.d + 4 * ν.Θ * ε ^ 30 * a by gcongr; degs)
  have deg := r.deg_amb_eq_add
  have size := r.size_ambient_le_two_mul_add
  have v := r.vanishing
  have sol := r.solves
  generalize r.p.amb r.N = M, r.p.multiples r.N = A, r.I = I at *
  obtain ⟨_, _, _, -⟩ := (mul true).facts
  have l (i) := (mul i).facts.2.2.2.2
  have i (j) := (v j).le
  have f : 𝒦.Frame M := by amb
  have key := Kit.le_dim_glued h.scale f (by degs) (fun i => by degs [deg i]) v l near
  obtain ⟨X, x, x', e⟩ : ∃ X, X ≤ _ ∧ X ≤ _ ∧ (A false ⊔ I false ⊔ 𝒦.zero M ν.Θ) ⊓ (A true ⊔ I true) = X := ⟨_, inf_le_left, inf_le_right, rfl⟩
  rw [e] at key
  clear e
  obtain ⟨S, _, _⟩ := exists_lies X
  have := r.countable
  have hX := x'.trans (sup_le (l _) (i _))
  have page : ∀ j, 𝒦.LiesInModPowOnPage ν.Θ j M (A j) X := Bool.forall_bool.2 ⟨⟨I false ⊔ 𝒦.zero M ν.Θ, by amb,
    by linarith only [M.share_sup_le (𝒦.page false) ν.Θ (I false) (𝒦.zero M ν.Θ), (v false).sound, f.proportion_part_zero false ν.Θ], by rwa [← sup_assoc]⟩,
    _, i true, by linarith only [(v true).sound, 𝒦.η_pos], x'⟩
  have mul' (j) : 𝒦.Multiples ν (ε ^ 30) j M (r.S ∪ S) (A j) := by simpa only [Amb.one_source, mul_one] using (mul j).mul 1 (r.S ∪ S)
  have n := h.narrow (κ := id) (fun j => (mul' j).branch h.roomy.toOrdered h.scale (by degs) (page j)) deg
  have up := n 1 ν.Θ X .one (by simp) (by degs) (by degs) (by rw [Amb.one_source, one_mul])
  simp only [one_mul, Amb.one_deg, Amb.one_tot, add_zero, Fintype.sum_bool, ← mul_add] at up
  have u := M.share_le_depth 𝒦.w ν.Θ X
  rw [← 𝒦.share_page_add_share_page_not true, Bool.not_true] at u
  have low (j) := (mul j).le_dim h.roomy.toOrdered h.scale f.size_le
  linarith only [key, up, low true, low false, sol.dim_inf_le f.valid (by degs) (by amb), h.scale.tiny 0,
    mul_le_mul_of_nonneg_left u (show 0 ≤ a * (ν.ε + ν.d + ε ^ 12) from mul_nonneg (by degs) (by degs [pow_pos h.ε_pos 12]))]

theorem large : (ν.Θ * ε - ε ^ 10) * a ≤ 𝒦.dim r.amb ν.Θ r.second.W := by
  have room := h.room
  obtain ⟨_, _, _, -⟩ := (h.multiples r true).facts
  obtain ⟨w, page⟩ := h.lattice_le_source_and_liesInModPow r
  have := r.size_ambient_le_two_mul_add
  have := r.countable
  have := r.lies
  have n := h.narrow (κ := not) (fun j => (h.multiples r !j).branch h.roomy.toOrdered h.scale (by degs) (page j)) r.deg_amb_eq_add
  obtain ⟨_, _, _, _, _, -⟩ := h.thinning r.first
  have := r.second.disjoint
  have one := h.le_dim_thinning r.first (by simpa only [mul_one] using h.equations (X := r.W) n r.first.G 1 (mul_one r.W).ge)
  have two := h.le_dim_thinning r.second (h.equations n r.second.G r.first.G.Q r.first.solves.le)
  rw [eq_sub_of_add_eq' (𝒦.mass_add true)] at one
  rw [Bool.not_false] at two
  have key := h.le_dim_glued r
  have ε0 := h.ε_pos
  have : 0 < a := by degs
  have d0 : 0 < ν.d := by degs
  have Θ0 : 0 < ν.Θ := by degs
  have p := mul_le_mul_of_nonneg_left (show (ν.ε + ν.d) * (a - ν.ε - ν.n) ≤ 2 * ν.d * (2 * ν.d) by apply mul_le_mul <;> degs) Θ0.le
  have q := mul_le_mul_of_nonneg_left (show ν.Θ ≤ ν.d by degs) (mul_pos Θ0 d0).le
  have s := mul_le_mul_of_nonneg_left h.le_a Θ0.le
  have u := mul_le_mul_of_nonneg_left (h.pow_le 30 12) (mul_pos Θ0 this).le
  have v := mul_le_mul_of_nonneg_right (h.small 1) (show 0 ≤ ε ^ 11 * a by positivity)
  linarith only [one, two, key, p, q, s, u, v, congr(ν.Θ * a * $h.ε_eq), h.le_mul 10, mul_le_mul_of_nonneg_right (h.pow_le 11 10) this.le,
    mul_le_mul_of_nonneg_right (h.small 0) (show 0 ≤ ε ^ 11 * a by positivity)]

theorem block : 𝒦.Block ν.Θ ε a r.amb r.second.S r.second.W := by
  have room := h.room
  obtain ⟨_, _, _, -⟩ := (h.multiples r true).facts
  obtain ⟨w, page⟩ := h.lattice_le_source_and_liesInModPow r
  have := r.size_ambient_le_two_mul_add
  have := r.lies
  obtain ⟨q, _, _, _, _, v, s⟩ := h.thinning r.first
  obtain ⟨q', _, _, lies, le, -, s'⟩ := h.thinning r.second
  have c := r.second.countable
  have deg (i) : r.amb.deg i = ν.ε + ν.n + ν.d := by rw [Amb.mul_deg, Amb.mul_deg, q.deg, q'.deg, add_zero, add_zero, r.deg_amb_eq_add]
  have page' (j) : 𝒦.LiesInModPowOnPage ν.Θ j r.amb (r.p.multiples r.N (!j) * r.first.G.Q.source * r.second.G.Q.source) r.second.W := by
    obtain ⟨-, -, -, _, -⟩ := (h.multiples r !j).facts
    have one := ((page j).mul r.first.G.Q r.countable).mono (r.first.solves.le.trans (mul_comm ..).le)
    have two := (one.mul r.second.G.Q r.first.countable).mono (r.second.solves.le.trans (mul_comm ..).le)
    rwa [mul_comm r.second.G.Q, mul_comm r.first.G.Q, mul_comm r.second.G.Q.source, mul_comm r.first.G.Q.source] at two
  have branch (j) : 𝒦.Branch ν.Θ (ε ^ 30) (9 * a ^ 2) ν.ε j (!j) r.amb r.second.S r.second.W := by
    have p := page' j
    cases j
    · rw [Data.TwistedBlockData.amb, mul_right_comm _ r.first.G.Q] at p ⊢
      rw [mul_right_comm _ r.first.G.Q.source] at p
      obtain ⟨-, _, -⟩ := h.isMatrix r.first.G
      refine ((h.multiples r true).mul r.second.G.Q (r.S ∪ r.second.G.Q.sites)).branch_cut h.roomy.toOrdered h.scale (by degs) r.first.G p ?_
        (by sites) (by sites)
      grw [mul_right_comm _ r.second.G.Q, (r.p.amb r.N * r.first.G.V * r.second.G.Q).share_le_share _ ν.Θ r.second.solves.le,
        (r.p.amb r.N * r.first.G.V).share_mul_source _ r.second.G.Q ν.Θ r.first.W, s]
    · exact ((h.multiples r false).mul r.first.G.Q r.first.S).branch_cut h.roomy.toOrdered h.scale (by degs) r.second.G p s' ‹_› ‹_›
  have n := h.narrow branch deg
  rw [h.ε_eq] at n
  refine ⟨h.scale.mono (by simpa using h.le_mul 0) (by degs), room.1, h.ε_pos, h.ε_le, by linarith only [h.le_mul 10], by amb, by degs,
    fun i => by degs [deg i], by degs, c, by sites, lies, le, fun F θ Y f d size hθ y => (n F θ Y f d size hθ y).trans ?_, h.large r⟩
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (h.pow_le 12 10) (by degs [f.plain]))

end Fits

end RankTwoForms.Lift.Kit
