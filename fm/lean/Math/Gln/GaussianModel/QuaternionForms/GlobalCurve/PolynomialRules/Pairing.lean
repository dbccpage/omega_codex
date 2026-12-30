import Gln.GaussianModel.QuaternionForms.GlobalCurve.PolynomialRules.Jets

noncomputable section
namespace QuaternionForms.Global.Polys
open GaussianFoundations.Laurent Set Function Filter Topology MeasureTheory MulOpposite
open GaussianFoundations (Flow)
variable {L S S' : Type} [CField L] [NRing S] [NRing S'] {Z : Flow} {α : Translations L Z} {κ : Measure Z} {β γ A B C P Q : Profile Z}
  {j j' : ℕ → Entire L} {u v : Poly (Entire L)} {w w' : ℕ} {c : Const L →ᵣ S} (x y : Var c) {T : Kernels α} {f : Two L} {g : 𝔖}
  {δ : Type*} [MulAction 𝔖 δ] {z : δ} {d : Poly₂ (Const L)}

def pairing (j : ℕ → Entire L) : Poly (Entire L) →+ S := .mk' (fun v => v.sum fun n a => x (j n) * y a) fun _ _ => Finsupp.sum_add_index' (by simp) (by simp [mul_add])

theorem pairing_eq (m : v ∈ width _ w) : pairing x y j v = ∑ n ∈ .range w, x (j n) * y (v n) :=
  v.sum_of_support_subset (fun _ k => Finset.mem_range.2 (m k)) (fun n a => x (j n) * y a) (by simp)

theorem copy_mem_width : g • v ∈ width _ w ↔ v ∈ width _ w := by simp [mem_width, smul_eq_zero_iff_eq]

theorem pairing_mul (a) : pairing x y j (op a • v) = pairing x y j v * y a := by
  obtain ⟨w, m⟩ := (eventually_width v).exists
  simp [pairing_eq x y m, pairing_eq x y (Submodule.smul_mem _ (op a) m), Finset.sum_mul, mul_assoc]

theorem copy_pairing : g • pairing x y j v = pairing x y (g • j) (g • v) := by
  obtain ⟨w, m⟩ := (eventually_width v).exists
  simp [pairing_eq x y m, pairing_eq x y (copy_mem_width.2 m), Finset.smul_sum]

theorem pairing_apart (h : j ⫫ z) (k : ⇑v ⫫ z) : pairing x y j v ⫫ z :=
  h.of₂ k fun g e f => by rw [copy_pairing, e, show g • v = v from DFunLike.coe_injective f]

abbrev entry (j : ℕ → Entire L) := pairing (Two.x L) (Two.y L) j

@[simp] theorem pair_entry : x.pair y (entry j v) = pairing x y j v := by simp [pairing, Finsupp.sum]

theorem mem_entries : f ∈ T.entries β P ↔ ∃ w j v, Kills (T.K β) w (fun n => (j n : Entire L)) ∧ ofEnt v ∈ T.K P ∧ v ∈ width _ w ∧ f = entry j v :=
  exists₃_congr fun w j v => by simp +contextual [and_assoc, pairing_eq (w := w)]

theorem Exact.entry_mem (h : Exact T β j) (m : v ∈ entPart (T.K P)) : entry j v ∈ T.entries β P :=
  let ⟨w, k⟩ := (eventually_width v).exists; mem_entries.2 ⟨w, j, v, h w, m, k, rfl⟩

theorem mem_lat : v ∈ T.lat P w ↔ ofEnt v ∈ T.K' P ∧ v ∈ width _ w := by simp [Kernels.lat]
@[simp] theorem swap_inv : T.swap⁻¹ = T.swap := inv_eq_of_mul_eq_one_left T.swap_swap
@[simp] theorem swap_swap_smul : T.swap • T.swap • z = z := by simp [← mul_smul, T.swap_swap]

theorem kills_swap (h : Kills (T.K' β) w (j ·)) : Kills (T.K β) w ((T.swap • j) ·) := kills_copy h (by simp [T.mem_K'])
theorem kills_swap' (h : Kills (T.K β) w (j ·)) : Kills (T.K' β) w ((T.swap • j) ·) := kills_copy h (by simp [T.mem_K'])

theorem exists_outer (m : f ∈ T.entries β P) (p : z ⫫ T.swap • T.frame) : ∃ (g : 𝔖) (w : _) (j : ℕ → Entire L) (v : _),
    Kills (T.K' β) w (j ·) ∧ v ∈ T.lat P w ∧ j ⫫ z ∧ ⇑v ⫫ z ∧ g • f = entry j v := by
  obtain ⟨w, j, v, h, k, l, rfl⟩ := mem_entries.1 m
  obtain ⟨g, e, p⟩ := p.symm.exists_copy (T.swap • (j, ⇑v))
  rw [← mul_smul, Prod.smul_mk, prod_apart] at p
  refine ⟨g * T.swap, w, _, (g * T.swap) • v, kills_copy h fun v m => ?_, mem_lat.2 ⟨?_, copy_mem_width.2 l⟩, p.1, p.2, copy_pairing ..⟩
  · simpa [mul_smul] using T.smul_mem (g := T.swap * g⁻¹ * T.swap) (by simp [mul_smul, inv_smul_eq_iff.2 e.symm]) (T.mem_K'.1 m)
  · simpa [T.mem_K', ofEnt_copy, mul_smul] using T.smul_mem (g := T.swap * g * T.swap) (by simp [mul_smul, e]) k

theorem mem_ideal (h : β.FitsInside P Q) (m : f ∈ T.entries β Q) : f ∈ T.ideal P := le_hull (Submodule.subset_span ⟨β, Q, 1, 1, h, f, m, by simp⟩)
@[simp] theorem hull_ideal : hull (Two.base L) (T.ideal P) = T.ideal P := hull_hull

theorem mul_mem_ideal (r : Two L) (m : f ∈ T.ideal P) : r * f ∈ T.ideal P := mul_mem_hull m r <| Submodule.span_le (p := (T.ideal P).colon r).2
  fun _ ⟨β, Q, s, g, h, f, m, e⟩ => le_hull (Submodule.subset_span ⟨β, Q, r * s, g, h, f, m, by rw [e, mul_assoc]⟩)

theorem copy_mem_ideal (g : 𝔖) (m : f ∈ T.ideal P) : g • f ∈ T.ideal P :=
  smul_mem_hull m g <| Submodule.span_le (p := RIdeal.pull (MulSemiringAction.toRingHom 𝔖 _ g) (T.ideal P)).2
    fun _ ⟨β, Q, s, k, h, f, m, e⟩ => le_hull (Submodule.subset_span ⟨β, Q, g • s, g * k, h, f, m, by simp [e, mul_smul]⟩)

theorem copy_mem_ideal_iff (g : 𝔖) : g • f ∈ T.ideal P ↔ f ∈ T.ideal P := ⟨by simpa using copy_mem_ideal (f := g • f) g⁻¹, copy_mem_ideal g⟩

theorem map_mem_ideal (x y : Var (Two.base L)) (h : ∀ β P', Profile.FitsInside β P P' → ∀ f ∈ T.entries β P', x.pair y f ∈ T.ideal Q) (m : f ∈ T.ideal P) :
    x.pair y f ∈ T.ideal Q := map_mem_hull m _ (by simp) <| Submodule.span_le (p := RIdeal.pull (x.pair y) (T.ideal Q)).2
  fun _ ⟨β, P', s, g, k, f, m, e⟩ => by simpa [e] using mul_mem_ideal _ (copy_mem_ideal g (h β P' k f m))

theorem outer_mem_ideal (h : β.FitsInside P Q) (k : Kills (T.K' β) w (j ·)) (m : v ∈ T.lat Q w) : entry j v ∈ T.ideal P :=
  (copy_mem_ideal_iff T.swap).1 <| mem_ideal h <| mem_entries.2
    ⟨w, _, _, kills_swap k, ofEnt_copy (v := v) _ ▸ m.1, copy_mem_width.2 (mem_lat.1 m).2, copy_pairing ..⟩

theorem row_eq_zero (m : d ∈ T.D P w) {n} (l : w ≤ n) : d n = 0 := by
  refine (show T.D P w ≤ (LinearMap.proj n).ker from Submodule.span_le.2 fun d ⟨_, v, φ, m, _, h⟩ => Kernels.Vanishes.eq_zero (T := T) ?_) m
  simpa [mem_width.1 (mem_lat.1 (m _)).2 n l] using h n

theorem exists_rows (m : d ∈ T.D P w) : ∃ w', ∀ n, d n ∈ width _ w' :=
  (eventually_all.2 fun n : Fin w => eventually_width (d n)).exists.imp fun _ h n =>
    if l : n < w then h ⟨n, l⟩ else by simp [row_eq_zero m (not_lt.1 l)]

def form (w w' : ℕ) (j j' : ℕ → Entire L) (d : Poly₂ (Const L)) : S := ∑ n ∈ .range w, ∑ m ∈ .range w', x (j n) * y (j' m) * c (d n m)

@[simp] theorem pair_form : x.pair y (form (Two.x L) (Two.y L) w w' j j' d) = form x y w w' j j' d := by simp [form]

variable (R : Rules α κ)

theorem form_eq (h : B.FitsInside γ.adj P) (m : d ∈ R.T.D P w) (r : ∀ n, d n ∈ width _ w') (k : Kills (R.K γ) w' (j' ·)) (p : j' ⫫ R.swap • R.frame) :
    ∃ v ∈ R.T.lat B w, form x y w w' j j' d = pairing x y j v := by
  let v : Poly (Entire L) := .onFinset (.range w) (fun n => ∑ i ∈ .range w', j' i * (entire L).ofConst (d n i))
    fun n => Not.imp_symm fun l => by simp [row_eq_zero m (by simpa using l)]
  have l : v ∈ width _ w := mem_width.2 fun n l => by simp [v, row_eq_zero m l]
  refine ⟨v, mem_lat.2 ⟨R.triangle (j := (j' ·)) h m r (by simpa using k) (p.of fun g e => funext fun n => congrArg CSubring.Ty.val (congrFun e n))
    fun n => map_sum (entire L).incl .., l⟩, ?_⟩
  simp [pairing_eq x y l, form, v, Finset.mul_sum, mul_assoc]

theorem form_mem (o : β.FitsInside A B) (h : B.FitsInside γ.adj P) (m : d ∈ R.T.D P w) (r : ∀ n, d n ∈ width _ w') (k : Kills (R.T.K' β) w (j ·))
    (k' : Kills (R.K γ) w' (j' ·)) (p : j' ⫫ R.swap • R.frame) : form (Two.x L) (Two.y L) w w' j j' d ∈ R.T.ideal A :=
  let ⟨_, m, e⟩ := form_eq (j := j) (Two.x L) (Two.y L) R h m r k' p; e ▸ outer_mem_ideal o k m

theorem form_mem_adj (o : γ.FitsInside A B) (h : B.FitsInside β.adj Q.adj) (l : Q ⋐ P) (m : d ∈ R.T.D P w) (r : ∀ n, d n ∈ width _ w')
    (k : Kills (R.T.K' β) w (j ·)) (k' : Kills (R.K γ) w' (j' ·)) (p : j ⫫ R.frame) (q : j ⫫ j') : form (Two.y L) (Two.x L) w w' j j' d ∈ R.T.ideal A := by
  let t : Poly₂ (Const L) := fun i => .onFinset (.range w) (fun n => R.swap • d n i)
    fun n => Not.imp_symm fun l => by simp [row_eq_zero m (by simpa using l)]
  refine (copy_mem_ideal_iff R.swap).1 (hull_ideal.le fun ε z => ?_)
  obtain ⟨a, s, n⟩ := exists_of_rk ((R.symmetric (d' := t) l m r fun _ _ => rfl).trans_lt (ENNReal.ofReal_pos.2 z))
  obtain ⟨b, e⟩ := OpField.regular a
  refine ⟨_, form_mem R o h (Submodule.smul_mem _ (op b) s) (w' := w) (fun i => mem_width.2 fun n l => by simp [t, row_eq_zero m l])
    (kills_swap' k') (kills_swap k) (p.smul _), 1 - a * b, R.swap • form (Two.y L) (Two.x L) w w' j j' d, 1, ?_, ?_⟩
  · rw [rank_one_sub (by rw [← mul_assoc, e]), rank_mul_quasi e]; exact n.le
  have comm n i : Two.y L (j n) ⫫ Two.x L (j' i) := NHom.apart _ (NHom.apart _ ((q.apply n).symm.apply i)).symm
  rw [mul_one, map_sub, map_one, mul_one_sub, sub_right_inj, form, form, Finset.sum_comm]
  simp only [(comm _ _).comm.eq]
  simp [t, Finset.smul_sum, Finset.sum_mul, mul_assoc]

theorem mul_mem_of_form (x₂ : Var c) {J : RIdeal S} (h : B.FitsInside C P) (m : v ∈ R.T.lat P w) (k : u ∈ entPart (R.K A)) (p : ⇑v ⫫ R.frame) (q : ⇑v ⫫ j')
    (one : ∀ w', ∀ d ∈ R.T.D B w, (∀ n, d n ∈ width _ w') → form x x₂ w w' j j' d ∈ J)
    (two : ∀ n, ∀ t ∈ entPart (R.K (A + C)), x (j n) * pairing x₂ y j' t ∈ J) : pairing x y j v * pairing x₂ y j' u ∈ hull c J := by
  let Φ : Poly₂ (Entire L) →+ S := .mk' (fun V => ∑ n ∈ .range w, x (j n) * pairing x₂ y j' (V n)) (by simp [mul_add, Finset.sum_add_distrib])
  have mul a V : Φ (op a • V) = Φ V * y a := by simp [Φ, pairing_mul, Finset.sum_mul, mul_assoc]
  let X : Submodule (Entire L)ᵐᵒᵖ _ := ⟨J.toAddSubmonoid.comap Φ, fun a V m => (congrArg (· ∈ J) (mul a.unop V)).mpr (J.mul_mem m _)⟩
  have le : entSpan (R.T.D B w) ⊔ box ⊤ (entPart (R.K (A + C))) ≤ X := by
    refine sup_le (Submodule.span_le.2 fun V ⟨d, m, e⟩ => ?_) fun V m => J.sum_mem (t := .range w) fun n _ => two n _ ((mem_box.1 m).2 n)
    obtain ⟨w', r⟩ := exists_rows m
    have this n := pairing_eq x₂ y (j := j') (v := toEnt (d n)) (w := w') (mem_width.2 fun i l => by simp [mem_width.1 (r n) i l])
    exact (congrArg (· ∈ J) (by simp [Φ, e, this, form, Finset.mul_sum, mul_assoc])).mp (one w' d m r)
  have eq : Φ (v · • u) = pairing x y j v * pairing x₂ y j' u := by
    obtain ⟨w', l⟩ := (eventually_width u).exists
    have this n := pairing_eq x₂ y (j := j') (v := v n • u) (w := w') (mem_width.2 fun i k => by simp [mem_width.1 l i k])
    have comm n i : y (v n) ⫫ x₂ (j' i) := NHom.apart _ (NHom.apart _ ((q.apply n).symm.apply i)).symm
    rw [pairing_eq x y (mem_lat.1 m).2, Finset.sum_mul]
    simp [Φ, this, pairing_eq _ _ l, Finset.mul_sum, mul_assoc, (comm _ _).comm.left_comm]
  intro ε z
  obtain ⟨t, r, s, l⟩ := R.binomial (v := (v · • u)) h (mem_box.2 ⟨fun i => ⟨_, Submodule.smul_mem _ (op (u i)) m, by simp⟩, fun n =>
    (congrArg (· ∈ R.K A) (by ext; simp)).mp (R.mul_mem (CSubring.Ty.coe_apart (p.apply n)) k)⟩) z
  obtain ⟨V, m, _, n, e⟩ := Submodule.mem_sup.1 (l (Submodule.mem_span_singleton_self _))
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 n
  exact ⟨Φ V, le m, r, Φ t, y a.unop, s, by rw [← eq, ← e, map_add, ← op_unop a, mul, mul]; simp⟩

end QuaternionForms.Global.Polys
