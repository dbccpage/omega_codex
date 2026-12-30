import Gln.GaussianModel.Ramanujan.FormalSchemes.Coverings.Fractions

namespace RamanujanBound.Formal.Space.Model
open TopologicalSpace Filter Topology Variety
variable {k : Type} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p] [IsAlgClosed k] {𝔛 : Space k p} (M : 𝔛.Model) {x : 𝔛.Z} {g : M.X.G}

def Agrees (F : M.X.formal M.X.A M.I) (n : ℕ) (x : 𝔛.Z) (φ : 𝔛.Series) : Prop :=
  ∀ s a, M.X.Approx F n s a → M.taylor x s * φ - M.taylor x a ∈ 𝔛.idealAt x ^ n

variable {M} {F : M.X.formal M.X.A M.I} {n : ℕ} {s : M.X.Form} {a : M.X.A} {φ ψ : 𝔛.Series}

theorem agrees_of (h : M.X.Approx F n s.val a) (hs : s.val ∉ (M.pt x).ideal) (e : M.taylor x s.val * φ - M.taylor x a ∈ 𝔛.idealAt x ^ n) :
    M.Agrees F n x φ := fun t b h' => by
  have := h.compat h' (M.pt x)
  rw [smul_eq_mul (M.I ^ n), Ideal.mul_top] at this
  rw [← Ideal.unit_mul_mem_iff_mem _ (M.isUnit_taylor hs)]
  convert add_mem (Cover.taylor_mem M this) (Ideal.mul_mem_left _ (M.taylor x t) e) using 1
  simp; ring

theorem Agrees.sub_mem (h : M.Agrees F n x φ) (h' : M.Agrees F n x ψ) : φ - ψ ∈ 𝔛.idealAt x ^ n := by
  obtain ⟨s, hs, a, e⟩ := Variety.exists_approx F n (M.pt x)
  rw [← Ideal.unit_mul_mem_iff_mem _ (M.isUnit_taylor hs)]
  simpa [mul_sub] using Ideal.sub_mem _ (h _ _ e) (h' _ _ e)

theorem Agrees.add {G : M.X.formal M.X.A M.I} (A : M.Agrees F n x φ) (B : M.Agrees G n x ψ) : M.Agrees (F + G) n x (φ + ψ) := by
  obtain ⟨s, hs, a, h⟩ := Variety.exists_approx F n (M.pt x)
  obtain ⟨t, ht, b, h'⟩ := Variety.exists_approx G n (M.pt x)
  replace h := h.mul_right t.val
  replace h' := h'.mul_left s.val
  rw [← Form.val_mul] at h h'
  refine agrees_of (h.add h') ((M.pt x).isPrime.mul_notMem hs ht) ?_
  simpa only [mul_add, map_add, add_sub_add_comm] using add_mem (A _ _ h) (B _ _ h')

theorem Agrees.smul (A : M.Agrees F n x φ) (c : k) : M.Agrees (c • F) n x (c • φ) := fun s a h => by
  rw [← algebraMap_smul M.X.A, approx_smul] at h
  simpa only [Algebra.smul_def, map_mul, AlgHom.commutes, mul_assoc] using A _ _ h

theorem eq_of_agrees (h : ∀ n, M.Agrees F n x φ) (h' : ∀ n, M.Agrees F n x ψ) : φ = ψ :=
  sub_eq_zero.1 <| MvPowerSeries.order_eq_top_iff.1 <| ENat.eq_top_iff_forall_ge.2 fun n => Cover.le_order ((h n).sub_mem (h' n))

theorem exists_agrees_on (hF : F ∈ M.X.O.formalDeg M.I g) (x : 𝔛.Z) :
    ∃ U : Opens 𝔛.Z, x ∈ U ∧ ∃ f ∈ 𝔛.deg U (M.weight g), ∀ y (h : y ∈ U) n, M.Agrees F n y (𝔛.series h f) := by
  obtain ⟨s, pos, c, hx, -⟩ := M.exists_form M.isEmbedding (x := x) univ_mem
  have (n : ℕ) : ∃ f ∈ 𝔛.deg (M.opens s) (M.weight g), ∀ y (h : y ∈ M.opens s), M.Agrees F n y (𝔛.series h f) := by
    obtain ⟨j, a, A⟩ := exists_approx_pow F n ((M.polarises pos).mem_radical s.mem)
    replace A := Mod.approx_proj hF A (s ^ j).deg
    rw [← Form.val_pow, M.X.O.proj_of_mem (Form.mem _)] at A
    have ns {y} (h : y ∈ M.opens s) : (s ^ j).val ∉ (M.pt y).ideal := mt ((M.pt y).isPrime.mem_of_pow_mem _) (M.mem_opens.1 h)
    obtain ⟨v, hv, e⟩ := 𝔛.exists_inverse c (M.on_mem _ (s ^ j).mem) fun y h => M.ev_on h _ ▸ mt (M.mem_pt _ y).2 (ns h)
    have m := SetLike.mul_mem_graded hv (M.on_mem _ (M.X.O.proj_mem ((s ^ j).deg + g) a))
    rw [map_add, neg_add_cancel_left] at m
    refine ⟨_, m, fun y h => agrees_of A (ns h) ?_⟩
    rw [← M.series_on h, ← map_mul, ← mul_assoc, e, one_mul, M.series_on, sub_self]
    exact zero_mem _
  choose f hf A using this
  obtain ⟨l, hl, e⟩ := 𝔛.exists_limit c (.bot _) (𝔛.isHomogeneous_ideal c) le_rfl hf fun n => Ideal.mem_sup_right <|
    (𝔛.mem_ideal_pow c (sub_mem (hf _) (hf _))).2 fun y h =>
      map_sub (𝔛.series h) _ _ ▸ Agrees.sub_mem (F := F) (by
        obtain ⟨t, ht, a, e⟩ := Variety.exists_approx F (n + 1) (M.pt y)
        exact agrees_of (e.mono n.le_succ) ht (Ideal.pow_le_pow_right n.le_succ (A _ y h _ _ e))) (A n y h)
  refine ⟨_, hx, l, hl, fun y h n t a H => ?_⟩
  have := Ideal.mem_map_of_mem (𝔛.series h) (e n)
  rw [bot_sup_eq, Ideal.map_pow, 𝔛.map_ideal_series c] at this
  simpa [mul_sub] using add_mem (Ideal.mul_mem_left _ (M.taylor y t) this) (A n y h t a H)

theorem exists_agrees (F : M.X.O.formalDeg M.I g) : ∃ f : 𝔛.deg ⊤ (M.weight g), ∀ x n, M.Agrees F n x (𝔛.taylor x f) := by
  choose U u f hf A using exists_agrees_on F.2
  obtain ⟨l, hl, e⟩ := 𝔛.exists_taylor_eq (F := fun x => 𝔛.series (u x) (f x)) fun x =>
    ⟨_, u x, _, hf x, fun y h => eq_of_agrees (A x y h) (A y y _)⟩
  exact ⟨⟨l, hl⟩, fun x => e x ▸ A x x _⟩

theorem approx_of_agrees (hF : F ∈ M.X.O.formalDeg M.I g) {f : 𝔛.Z → 𝔛.Series} (A : ∀ x, M.Agrees F n x (f x)) (ha : a ∈ M.X.deg (s.deg + g))
    (e : ∀ x, M.taylor x s.val * f x - M.taylor x a ∈ 𝔛.idealAt x ^ n) : M.X.Approx F n s.val a := by
  refine sub_eq_zero.1 (Lefschetz₂.section_eq_zero fun ξ z => ?_)
  obtain ⟨t, ht, b, hb, h⟩ := Mod.exists_approx hF n ξ
  obtain ⟨c, hc, m⟩ := Cover.mem_near M (N := n) z (sub_mem (M.X.mul_mem s.mem hb rfl) (M.X.mul_mem t.mem ha)) <| .of_forall fun x => by
    convert sub_mem (Ideal.mul_mem_left _ (M.taylor x t.val) (e x)) (Ideal.mul_mem_left _ (M.taylor x s.val) (A x _ _ h)) using 1
    simp; ring
  refine ⟨c * t, ξ.isPrime.mul_notMem hc ht, ?_⟩
  rw [smul_sub, sub_eq_zero, ← map_smul, smul_smul, Form.val_mul, mul_right_comm]
  exact (h.mul_left (c.val * s.val)).congr (m' := c.val * t.val * a) (by simpa [mul_sub, mul_assoc] using m)

theorem exists_approx_of_mem {f : 𝔛.O ⊤} (hf : f ∈ 𝔛.deg ⊤ (M.weight g)) (n : ℕ) (ξ) (z : ξ ∈ M.X.zeros M.I) : ∃ s : M.X.Form, s.val ∉ ξ.ideal ∧
    ∃ a ∈ M.X.deg (s.deg + g), ∀ x, M.taylor x s.val * 𝔛.taylor x f - M.taylor x a ∈ 𝔛.idealAt x ^ n := by
  obtain ⟨x, l⟩ := Cover.exists_le_pt M z
  obtain ⟨s, hs, a, ha, h⟩ := Cover.exists_fraction M (x := x) (.taylor hf) n
  rw [add_comm] at ha
  obtain ⟨m, h⟩ := (𝔛.eventually_taylor_mul_mem (M.ring_mem s.mem)
    (sub_mem (SetLike.mul_mem_graded (M.ring_mem s.mem) hf) (map_add M.weight _ _ ▸ M.ring_mem ha)) (N := n) (by simpa using h)).exists
  exact ⟨s ^ (m + 1), fun H => hs (l (ξ.isPrime.mem_of_pow_mem _ H)), _, M.X.mul_mem (s ^ m).mem ha (by simp [add_smul, add_assoc]),
    fun y => by simpa [mul_sub, mul_assoc, pow_succ] using h y⟩

theorem exists_formal_agrees (f : 𝔛.deg ⊤ (M.weight g)) : ∃ F : M.X.O.formalDeg M.I g, ∀ x n, M.Agrees F n x (𝔛.taylor x f) := by
  choose s hs a ha e using exists_approx_of_mem f.2
  obtain ⟨F, hF⟩ := exists_formal (I := M.I) (fun n t b => ∃ ξ z, (s n ξ z).val = t ∧ a n ξ z = b) (fun n ξ z => ⟨_, hs n ξ z, _, ξ, z, rfl, rfl⟩) <| by
    rintro n n' _ _ _ _ l ⟨η, u, rfl, rfl⟩ ⟨η', u', rfl, rfl⟩ ξ z
    rw [smul_eq_mul (M.I ^ n), Ideal.mul_top]
    refine Cover.mem_near M z (sub_mem (M.X.mul_mem (Form.mem _) (ha ..) rfl) (M.X.mul_mem (Form.mem _) (ha ..))) (.of_forall fun y => ?_)
    convert sub_mem (Ideal.mul_mem_left _ (M.taylor y (s n η u).val) (Ideal.pow_le_pow_right l (e n' η' u' y)))
      (Ideal.mul_mem_left _ (M.taylor y (s n' η' u').val) (e n η u y)) using 1
    simp; ring
  have A (n) (ξ) (z) := hF n _ _ ⟨ξ, z, rfl, rfl⟩
  exact ⟨⟨F, Mod.mem_formalDeg fun n ξ z => ⟨_, hs n ξ z, _, ha n ξ z, A n ξ z⟩⟩, fun x n => agrees_of (A n _ (Cover.pt_mem M x)) (hs _ _ _) (e ..)⟩

variable (M g) in
theorem exists_sections : ∃ e : M.X.O.formalDeg M.I g ≃ₗ[k] 𝔛.deg ⊤ (M.weight g), ∀ F x n, M.Agrees F.1 n x (𝔛.taylor x (e F)) := by
  choose e A using exists_agrees (M := M) (g := g)
  let x : 𝔛.Z := Classical.arbitrary _
  have eq {F : M.X.O.formalDeg M.I g} {f : 𝔛.deg ⊤ (M.weight g)} (h : ∀ n, M.Agrees F n x (𝔛.taylor x f)) : e F = f :=
    Subtype.ext <| sub_eq_zero.1 <| 𝔛.eq_zero_of_taylor x (sub_mem (e F).2 f.2) (by rw [map_sub, eq_of_agrees (A F x) h, sub_self])
  refine ⟨.ofBijective ⟨⟨e, fun F G => eq fun n => ?_⟩, fun c F => eq fun n => ?_⟩ ⟨fun F G (h : e F = e G) => ?_, fun f => ?_⟩, A⟩
  · simpa only [Submodule.coe_add, map_add] using (A F x n).add (A G x n)
  · simpa only [Submodule.coe_smul, map_smul, RingHom.id_apply] using (A F x n).smul c
  · refine Subtype.ext (formal_ext fun n ξ _ => ?_)
    obtain ⟨s, hs, a, ha, H⟩ := Mod.exists_approx F.2 n ξ
    exact ⟨s, hs, a, H, approx_of_agrees G.2 (A G · n) ha fun x => h ▸ A F x n _ _ H⟩
  · exact (exists_formal_agrees f).imp fun _ h => eq (h x)

variable (M g) in
noncomputable def sections : M.X.O.formalDeg M.I g ≃ₗ[k] 𝔛.deg ⊤ (M.weight g) := (M.exists_sections g).choose

theorem agrees_sections (F : M.X.O.formalDeg M.I g) (x : 𝔛.Z) (n : ℕ) : M.Agrees F n x (𝔛.taylor x (M.sections g F)) :=
  (M.exists_sections g).choose_spec F x n

theorem smul_eq_toFormal_iff (F : M.X.O.formalDeg M.I g) (ha : a ∈ M.X.deg (s.deg + g)) :
    s.val • F.1 = M.X.toFormal _ M.I a ↔ M.ring s.val * M.sections g F = M.ring a := by
  rw [smul_eq_toFormal]
  refine ⟨fun h => ?_, fun e n => approx_of_agrees F.2 (agrees_sections F · n) ha (by simp [← e])⟩
  let x : 𝔛.Z := Classical.arbitrary _
  refine sub_eq_zero.1 <| 𝔛.eq_zero_of_taylor x
    (sub_mem (SetLike.mul_mem_graded (M.ring_mem s.mem) (M.sections g F).2) (map_add M.weight _ _ ▸ M.ring_mem ha)) <|
    MvPowerSeries.order_eq_top_iff.1 <| ENat.eq_top_iff_forall_ge.2 fun n => Cover.le_order (x := x) ?_
  simpa using agrees_sections F x n _ _ (h n)

theorem exists_pow_smul (fg : (𝔛.deg ⊤ (M.weight g)).FG)
    (h : ∀ f ∈ 𝔛.deg ⊤ (M.weight g), ∀ᶠ m : ℕ in atTop, ∃ a ∈ M.X.deg (m • s.deg + g), M.ring a = M.ring s.val ^ m * f) :
    ∃ m : ℕ, ∀ F ∈ M.X.O.formalDeg M.I g, ∃ a, (s ^ m).val • F = M.X.toFormal _ M.I a := by
  obtain ⟨S, e⟩ := fg
  obtain ⟨m, H⟩ := ((eventually_all_finset S).2 fun f m => h f (e.le (Submodule.subset_span m))).exists
  have le : 𝔛.deg ⊤ (M.weight g) ≤ ((M.X.deg (m • s.deg + g)).map M.ring.toLinearMap).comap (LinearMap.mulLeft k (M.ring s.val ^ m)) :=
    e.ge.trans (Submodule.span_le.2 H)
  have (f : 𝔛.deg ⊤ (M.weight g)) : ∃ a ∈ M.X.deg ((s ^ m).deg + g), M.ring (s ^ m).val * f = M.ring a := by
    simpa [eq_comm] using le f.2
  choose a ha E using this
  have key (F : M.X.O.formalDeg M.I g) := (smul_eq_toFormal_iff F (ha (M.sections g F))).2 (E _)
  rw [Subtype.forall] at key
  dsimp only at key
  exact ⟨m, fun F hF => ⟨_, key F hF⟩⟩

end RamanujanBound.Formal.Space.Model
