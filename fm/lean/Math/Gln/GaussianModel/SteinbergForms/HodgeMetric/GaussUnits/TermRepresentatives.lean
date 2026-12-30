import Gln.GaussianModel.SteinbergForms.HodgeMetric.GaussUnits.ApproximateInclusions
import Gln.GaussianModel.SteinbergForms.HodgeMetric.GaussUnits.NarrowDenominators

noncomputable section

namespace SteinbergForms.Tame

open GaussianFoundations GaussianFoundations.Laurent Maass RankTwoForms Filter Topology Filling Cover Cover.Frac
open ValuedField hiding Lies Basis
open SteinbergRankThree (Bop)
open Filling.Divisor (deg)

variable [SteinbergRankThree.Datum] {n : ℕ} {K : Lin} [Tensor K] [ValuedField K] {Y : Fibre n K} {𝒰 : Ultrafilter ℕ} [Unbounded (𝒰 : Filter ℕ)] (v : Y.Vertex)
  {x u : Frac Y 𝒰} {r r' : ℕ → Y.Pt → Bop K} {V : ℕ → Y.ring} {I J : Type} [Fintype I] [Fintype J] {W : Set Site} {s t ε : ℝ}

omit [Unbounded (𝒰 : Filter ℕ)] in
theorem rank_le (h : Rand.mk 𝒰 (fun _ => v.mean) r = Rand.mk _ _ r') (p : 0 < ε) : ∀ᶠ i in 𝒰, v.rank (r i - r' i) ≤ ε :=
  (tendsto_joint 𝒰 (fun _ => v.mean) fun p => ((r - r') p.1 p.2).rank).eventually_le_const ((Rand.mk_eq.1 h).trans_lt p)

structure Rep (x : Frac Y 𝒰) (r : ℕ → Y.Pt → Bop K) : Prop extends Ops Y r where
  eq : Frac.on (fun _ => v) x = Rand.mk _ _ r

theorem exists_deep {t} (h : count (fun _ => v) t x ≤ 0) (w : W.Countable) (le : Y.sites ⊆ W) (o : Lies Wᶜ x) :
    ∃ r U, Rep v x r ∧ U.Countable ∧ Disjoint W U ∧ ∀ i y, (r i y).On U ∧ (r i y).Deep (t i) := by
  obtain ⟨a, deep, e⟩ := Frac.Deep.of_count h
  obtain ⟨c, f, u, q⟩ := x.exists_denom
  obtain ⟨π, fix, o⟩ := o.exists_copy w (Nominal.lies (c, f))
  obtain ⟨U, l, k, o⟩ := o.exists_countable
  obtain ⟨z, inj, new⟩ := Site.exists_new ℕ (w.union k)
  choose T cT on using fun i y => (a i y).exists_on
  choose g fixes into using fun i y => Twigs.exists_perm_into (R := .range z) k (cT i y)
    (Set.infinite_of_injective_forall_mem inj fun j => ⟨⟨j, rfl⟩, fun m => new j (.inr m)⟩)
  have d : Disjoint W (U ∪ .range z) := Set.disjoint_right.2 fun s m => m.elim (l ·) fun ⟨j, e⟩ m => new j (.inl (e ▸ m))
  replace on (i y) := ((on i y).perm (g i y)).mono (into i y)
  refine ⟨_, _, ⟨⟨fun i y => (on i y).mono (d.mono_left le).subset_compl_left, fun i => ⟨_, fun y => (deep i y).perm _⟩⟩, ?_⟩,
    k.union (Set.countable_range z), d, fun i y => ⟨on i y, (deep i y).perm _⟩⟩
  replace q := congr(Frac.on (fun _ => v) (π • $q))
  refine (((isUnit_perm π).2 u).map (Frac.on fun _ => v)).mul_right_cancel ?_
  simp only [smul_mul', fix, smul_of, map_mul, on_of, Rand.of_apply] at q ⊢
  rw [q, eq_comm, ← map_mul, Rand.mk_eq]
  rw [e, ← map_mul, Rand.mk_eq] at q
  refine (Weight.congr _ fun ⟨i, y⟩ => .trans ?_ (Bop.rank_perm (g i y) _)).trans_le q
  simp only [Pi.sub_apply, Pi.mul_apply, smul_sub, smul_mul']
  rw [(on_of_lies ((lies_prod.1 o).1.apply i) y).fixed (fixes i y), (on_of_lies ((lies_prod.1 o).2.apply i) y).fixed (fixes i y)]

theorem exists_count [v.Good] (x : Frac Y 𝒰) : ∃ t, count (fun _ => v) t x ≤ 0 := by
  obtain ⟨c, f, e, -, l⟩ := Frac.exists_normal (t := 1) (fun _ => v) x fun _ => one_pos
  choose s h using fun i => v.exists_ae_le (f i).2.choose_spec
  have := le_count_mul (fun _ => v) x (of 𝒰 c) (s · - 2) 1 (s · - 1) fun _ => by simp; linarith
  rw [e, (Frac.Deep.of_lattice (.of_forall h)).count_eq (by simp)] at this
  exact ⟨(s · - 2), by linarith⟩

theorem exists_rep [v.Good] (o : Lies Y.sitesᶜ x) : ∃ r, Rep v x r := have ⟨r, _, h, _⟩ := exists_deep v (exists_count v x).choose_spec Y.countable le_rfl o; ⟨r, h⟩

variable {v} [NeZero n]

theorem Rep.one : Rep v (1 : Frac Y 𝒰) 1 := ⟨⟨fun _ => .one, fun _ => ⟨0, fun _ => .one⟩⟩, by simp⟩

theorem Rep.mul (h : Rep v x r) (k : Rep v u r') : Rep v (x * u) (r * r') := ⟨h.1.mul k.1, by simp [h.eq, k.eq]⟩

theorem lies_inv (h : Lies W x) : Lies W x⁻¹ := h.of fun g e => by rw [Cover.perm_inv, e]

def Comb (s : ℝ) (θ : J → Frac Y 𝒰 × Frac Y 𝒰) (q : J → ℝ) (x : Frac Y 𝒰) : Prop := ∀ E : Filling.Divisor n, 0 ≤ E → both s ≤ deg E →
  ∃ b : J → Frac Y 𝒰, (∀ j, b j ∈ S Y 𝒰 E ∧ Above (q j) (b j)) ∧ x = ∑ j, (θ j).1 * (θ j).2 * b j

theorem Comb.add {θ : I → _} {θ' : J → _} {q q'} (h : Comb s θ q x) (k : Comb s θ' q' (u - x)) : Comb s (Sum.elim θ θ') (Sum.elim q q') u := fun E p l =>
  have ⟨a, m, e⟩ := h E p l; have ⟨b, n, f⟩ := k E p l; ⟨Sum.elim a b, Sum.forall.2 ⟨m, n⟩, by simp [← e, ← f]⟩

theorem Comb.smul {θ : J → _} {q} (h : Comb s θ q x) (g : Laurent.Sym) : Comb s (g • θ) q (g • x) := fun E p l =>
  have ⟨b, m, e⟩ := h E p l; ⟨g • b, fun j => ⟨smul_S g (m j).1, (m j).2.smul g⟩, by simp [e, Finset.smul_sum]⟩

structure Basis (u : Frac Y 𝒰) (V : ℕ → Y.ring) : Prop where
  narrow : Narrow 𝒰 0 V
  lies : Lies Y.sitesᶜ V
  eq : ∃ c, Unital 𝒰 c ∧ u * of 𝒰 c = of 𝒰 V

theorem exists_basis (m : u ∈ S Y 𝒰 0) (w : W.Countable) (o : Lies Wᶜ u) (p : Lies Y.sitesᶜ u) : ∃ V, Basis u V ∧ Lies Wᶜ V := by
  obtain ⟨c, f, unit, o, h⟩ := exists_unital (fun _ : Unit => m) (w.union Y.countable) (lies_pi.2 fun _ => by simpa using o.inter p)
  replace o := (lies_prod.1 o).2.apply ()
  exact ⟨_, ⟨(h ()).1, o.mono (by simp), c, unit, (h ()).2⟩, o.mono (by simp)⟩

theorem Basis.acts (h : Basis u V) (s t) (l : s < t := by linarith) : ∀ᶠ i in 𝒰, Y.Acts (wt n s) (wt n t) (V i).1 :=
  (h.narrow _ (sub_pos.2 l)).mono fun i m => .of_mem m (on_of_lies (h.lies.apply i)) (by simp)

variable (Y) in
theorem exists_powers (p : 0 ≤ s) : ∃ (E : Fin n × Fin n → Filling.Divisor n) (x : _ → Y.ring),
    (∀ e, 0 ≤ E e ∧ deg (E e) = both s ∧ Y.gauss.height (E e) = 0) ∧ (∀ e, Y.gauss.Integral (wt n s - E e) (x e).1 ∧ Off Y.sites (x e).1) ∧
      ∀ t, n * s ≤ t → Λ Y t ≤ Finset.univ.sup fun e => im Y (t - s) t (x e).1 := by
  let E (e : Fin n × Fin n) : Filling.Divisor n := .single (.coord 0 e.1) s + .single (.coord 1 e.2) s
  have d (e) : deg (E e) = both s := by ext k; fin_cases k <;> simp [E]
  have z (k i) : Y.gauss.height (.single (.coord k i) s) = 0 := by rw [← Finsupp.smul_single_one, map_smul, Y.gauss_height, smul_zero]
  have pos (l : Wall n) : 0 ≤ Finsupp.single l s := Finsupp.single_nonneg.2 p
  choose x y h o o' using fun e => Y.exists_unit (D := wt n s - E e) (by ext; simp [d]) Y.countable
  refine ⟨E, fun e => ⟨x e, _, (h e).1.mem⟩, fun e => ⟨add_nonneg (pos _) (pos _), d e, by simp [E, z]⟩, fun e => ⟨Fibre.integral_iff.2 (h e).1, o e⟩, fun t l => ?_⟩
  have gen {D} (k) (l : n * s ≤ deg D k) : Y.gauss.lattice D = Finset.univ.sup fun i => (Y.act (D - .single (.coord k i) s) D 1).act (Y.gauss.lattice _) :=
    (Y.graded.lattice_eq (k := k) (fun _ => rfl) (fun _ => p) (by simpa)).trans (by simp [Y.gauss.lattice_inf_part (pos _) (sub_add_cancel ..), z])
  rw [Λ, ← Y.gauss_lattice, gen 0 (by simpa)]
  refine Finset.sup_le fun i _ => act_le_iff.2 ((gen 1 (by simpa)).trans_le (Finset.sup_le fun j _ => act_le_iff.1 (Finset.le_sup_of_le (Finset.mem_univ (i, j)) ?_)))
  replace h : Y.Inverse (wt n t - .single (.coord 0 i) s - .single (.coord 1 j) s - wt n (t - s)) (x (i, j)) (y (i, j)) := by convert h (i, j) using 1; simp [E]; abel
  have a : Y.Acts _ _ _ := ⟨h.1.mem, o (i, j)⟩
  have one {D} (l) := Frames.Acts.one (Y := Y.toFrames) (sub_le_self D (pos l))
  rw [← h.act_lattice Y.gauss (by ext k; fin_cases k <;> simp) (o _) (o' _), ← act_comp _ (Y.act (_ - _ - _) _ 1), ← (one _).act_mul a, ← act_comp,
    ← (one _).act_mul ((one _).mul a), one_mul, one_mul, Y.gauss_lattice, im]

theorem Comb.exists_forms {θ : J → _} {q} {U : J → ℕ → Y.ring} (h : Comb s θ q (x * u)) (p : 0 ≤ s) (b : Basis u V) (k : ∀ j, Basis (θ j).2 (U j))
    (o : Lies Y.sitesᶜ (x, fun j => (θ j).1)) : ∃ (z : Fin n × Fin n → Y.ring) (c : ℕ → Y.ring) (f : _ → J → ℕ → Y.ring),
      (∀ e, Fits Y s (z e).1) ∧ (∀ t, n * s ≤ t → Λ Y t ≤ Finset.univ.sup fun e => im Y (t - s) t (z e).1) ∧
      (∀ e, x * of 𝒰 (V * (c * fun _ => z e)) = ∑ j, (θ j).1 * of 𝒰 (U j * f e j)) ∧ ∀ η > 0, ∀ᶠ i in 𝒰,
        (NearUnit Y η η (c i).1 ∧ Off Y.sites (c i).1) ∧ ∀ e j, Y.gauss.Vanishes (wt n s + wt n η) (q j - η) (f e j i).1 ∧ Off Y.sites (f e j i).1 := by
  obtain ⟨E, z, hE, hz, gen⟩ := exists_powers Y p
  have key (e : Fin n × Fin n) : ∃ a : J → Frac Y 𝒰, (∀ j, a j ∈ S Y 𝒰 (E e)) ∧ (∀ j, Above (q j) (a j)) ∧ Lies Y.sitesᶜ a ∧ x * of 𝒰 V = ∑ j, (θ j).1 * of 𝒰 (U j) * a j := by
    obtain ⟨a, m, eq⟩ := h _ (hE e).1 (hE e).2.1.ge
    obtain ⟨c, hc, ec⟩ := b.eq
    choose d hd ed using (k · |>.eq)
    have inv (j) : (of 𝒰 (d j))⁻¹ ∈ S Y 𝒰 0 := mem_of_near fun ε p => ⟨0, by simp [p.le], _, (hd j).mem, 1, by simpa using exact_le one_exact,
      (sub_le_self _ p.le).trans (Frac.isUnit_iff_norm.1 (hd j).isGauss.unit), by simp [inv_mul (hd j).isGauss.unit, p.le]⟩
    obtain ⟨g, fix, o⟩ := (lies_prod.2 ⟨o, lies_prod.2 ⟨b.lies, lies_pi.2 (k · |>.lies)⟩⟩).exists_copy Y.countable
      (Nominal.lies fun j => (of 𝒰 (d j))⁻¹ * a j * of 𝒰 c)
    refine ⟨_, fun j => smul_S g (mul_S (mul_S (inv j) (m j).1 rfl) hc.mem),
      fun j => (((hd j).isGauss.above_inv.mul (m j).2 le_rfl).mul hc.isGauss.above).smul g, o, ?_⟩
    have : x * of 𝒰 V = ∑ j, (θ j).1 * of 𝒰 (U j) * ((of 𝒰 (d j))⁻¹ * a j * of 𝒰 c) := by
      rw [← ec, ← mul_assoc, eq, Finset.sum_mul]
      simp only [← ed, mul_assoc, ← mul_assoc (of 𝒰 (d _)), mul_inv (hd _).isGauss.unit, one_mul]
    simp only [Prod.smul_mk, Prod.mk.injEq, @funext_iff J, Pi.smul_apply] at fix
    simpa only [Finset.smul_sum, Pi.smul_apply, smul_mul', smul_of, fix] using congr(g • $this)
  choose a m above on eq using key
  obtain ⟨c, f, hc, o, hf⟩ := exists_unital (fun e : _ × J => m e.1 e.2) Y.countable (lies_pi.2 fun e => (on e.1).apply e.2)
  rw [lies_prod] at o
  obtain ⟨d, hd⟩ := exists_vanishes (p := (q ·.2)) (hf · |>.1) o.2 (fun e => (hE e.1).2.2) fun e => (hf e).2 ▸ (above e.1 e.2).mul hc.isGauss.above
  refine ⟨z, c * d, fun e j => f (e, j) * d * fun _ => z e,
    fun e => ⟨p, ((hz e).1.vanishes.change (Y.forms_mono (sub_le_self _ (hE e).1) (hz e).1.mem) (by simp [hE])).integral, (hz e).2⟩, gen, fun e => ?_, fun η q => ?_⟩
  · simp only [map_mul, ← (hf _).2, ← mul_assoc, eq e, Finset.sum_mul]
  filter_upwards [hc _ (half_pos q), hd _ (half_pos q), hd η q] with i a b k
  exact ⟨⟨(a.mul b.1).mono, .mul (on_of_lies (o.1.apply i)) b.2.1⟩, fun e j =>
    ⟨((k.2.2 (e, j)).mul (hz e).1.vanishes).mono (by simp), .mul (.mul (on_of_lies ((o.2.apply (e, j)).apply i)) b.2.1) (hz e).2⟩⟩

end SteinbergForms.Tame
