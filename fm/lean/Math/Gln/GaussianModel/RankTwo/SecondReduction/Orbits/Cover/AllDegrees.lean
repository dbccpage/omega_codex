import Gln.GaussianModel.RankTwo.Planes.Polynomials.Jets

noncomputable section
namespace RankTwoForms.Planes
open GaussianFoundations Maass Filter Polynomial
open GaussianFoundations.Motives (Qbar)

variable {τ : Scale} {Q : Width τ} {R : (τ → Qbar) → Prop} {κ κ' μ : Type} [Finite κ] [Finite κ'] [Finite μ] {L : Lin}
  {S T : τ → Qbar[X] → Qbar[X]} {f g m : τ → Qbar[X]} {t v : ℝ}

class Width.Full (Q : Width τ) : Prop where
  le (i) : τ.N i ≤ Q i

variable (Q κ κ' T) in
def Width.Fits : Prop := ∀ᶠ i in τ.𝒰, ∀ p : Qbar[X], p.degree < (Nat.card κ * Q i : ℕ) → (T i p).degree < (Nat.card κ' * Q i : ℕ)

omit [Finite κ] [Finite κ'] in
theorem Width.fits_of_le (h : ∀ i p, (T i p).degree ≤ p.degree) (l : Nat.card κ ≤ Nat.card κ') : Q.Fits κ κ' T :=
  .of_forall fun i p d => ((h i p).trans_lt d).trans_le (by gcongr)

theorem IsOper.fits [PolyClosed R] [Q.Linear] [Q.Full] (h : IsOper R T) : ∀ᶠ n in atTop, Q.Fits κ (Fin n) T := by
  choose k l most using fun i => (Finset.Iic (Nat.card κ * Q i)).exists_max_image (fun k => (T i (X ^ k)).natDegree) Finset.nonempty_Iic
  obtain ⟨c, b⟩ := (h.poly (.X_pow (n := k) ((Width.Linear.short.mul _).mono (.of_forall fun i => Finset.mem_Iic.1 (l i))))).short
  filter_upwards [eventually_gt_atTop c] with n lt
  filter_upwards [b] with i b p d
  rw [← mem_degreeLT, p.as_sum_support, ← (h.linear i).mk'_apply, map_sum]
  refine Submodule.sum_mem _ fun j m => ?_
  rw [← smul_X_eq_monomial, map_smul]
  refine Submodule.smul_mem _ _ (mem_degreeLT.2 (degree_le_natDegree.trans_lt (Nat.cast_lt.2 ?_)))
  exact ((most i j (Finset.mem_Iic.2 (Nat.cast_lt.1 ((le_degree_of_mem_supp _ m).trans_lt d)).le)).trans b).trans_lt
    (Nat.mul_lt_mul_of_lt_of_le (by simpa) (Width.Full.le i) (Q.pos i))

namespace Acts
variable (𝒜 : Acts Q R L)

def whole : AddSubgroup (∀ n, Fin n → L.M) where
  carrier := {y | ∀ᶠ n in atTop, ∀ k, y k = 𝒜.oper _ _ (fun _ p => p) (y n)}
  zero_mem' := by simp
  add_mem' h k := (h.and k).mono fun _ h k => by simp [← h.1 k, ← h.2 k]
  neg_mem' h := h.mono fun _ h k => by simp [← h k]

def Whole : Type := 𝒜.whole

instance : AddCommGroup 𝒜.Whole := inferInstanceAs (AddCommGroup 𝒜.whole)

variable [PolyClosed R] [Q.Linear]

theorem oper_oper_of_fits (h : IsOper R S) (h' : IsOper R T) (d : Q.Fits κ κ' T) (x) :
    𝒜.oper κ' μ S (𝒜.oper κ κ' T x) = 𝒜.oper κ μ (fun i p => S i (T i p)) x := by
  rw [𝒜.oper_oper_cut h h', 𝒜.oper_congr_cut (h.comp ((IsOper.cut _).comp h')) (S := fun i p => S i (T i p))
    (d.mono fun i d p l => by rw [cut_eq_self (d p l)])]

variable [Q.Full]

private def lift (h : IsOper R T) : (κ → L.M) →+ 𝒜.Whole :=
  .mk' (fun x => ⟨fun n => 𝒜.oper κ (Fin n) T x, (h.fits (Q := Q) (κ := κ)).mono fun _ d _ => (𝒜.oper_oper_of_fits .id h d x).symm⟩)
    fun _ _ => Subtype.ext (funext fun _ => map_add ..)

private theorem exists_mk (y : 𝒜.Whole) : ∀ᶠ n in atTop, ∃ x : Fin n → L.M, 𝒜.lift .id x = y :=
  y.2.mono fun n h => ⟨y.1 n, Subtype.ext (funext fun k => (h k).symm)⟩

private theorem exists_app (h : IsOper R S) : ∃ a : 𝒜.Whole →+ μ → L.M, ∀ {κ : Type} [Finite κ] {T} (h : IsOper R T) (x : κ → L.M),
    a (𝒜.lift h x) = 𝒜.oper κ μ (fun i p => S i (T i p)) x := by
  have k {κ : Type} [Finite κ] {T} (t : IsOper R T) (x : κ → L.M) :
      ∀ᶠ n in atTop, 𝒜.oper _ μ S ((𝒜.lift t x).1 n) = 𝒜.oper κ μ (fun i p => S i (T i p)) x := t.fits.mono fun _ d => 𝒜.oper_oper_of_fits h t d x
  have (y : 𝒜.Whole) : ∃ z, ∀ᶠ n in atTop, 𝒜.oper _ μ S (y.1 n) = z := by
    obtain ⟨n, x, rfl⟩ := (𝒜.exists_mk y).exists; exact ⟨_, k .id x⟩
  choose a e using this
  refine ⟨.mk' a fun y z => ?_, fun t x => ?_⟩
  · obtain ⟨n, p, q, r⟩ := ((e (y + z)).and ((e y).and (e z))).exists
    rw [← p, ← q, ← r]; exact map_add (𝒜.oper _ μ S) ..
  · obtain ⟨n, p, q⟩ := ((e _).and (k t x)).exists; exact p.symm.trans q

private theorem exists_run (S) : ∃ a : 𝒜.Whole →+ 𝒜.Whole, ∀ (s : IsOper R S) {κ : Type} [Finite κ] {T} (h : IsOper R T) (x : κ → L.M),
    a (𝒜.lift h x) = 𝒜.lift (s.comp h) x := by
  by_cases s : IsOper R S
  swap; exact ⟨0, fun h => (s h).elim⟩
  choose a e using fun n => 𝒜.exists_app (μ := Fin n) s
  refine ⟨.mk' (fun y => ⟨(a · y), ?_⟩) fun _ _ => Subtype.ext (funext fun _ => map_add ..), fun _ _ _ _ h x => Subtype.ext (funext fun n => e n h x)⟩
  obtain ⟨n, x, rfl⟩ := (𝒜.exists_mk y).exists
  simp only [e]; exact (𝒜.lift s x).2

variable (κ) in
def emb : (κ → L.M) →+ 𝒜.Whole := 𝒜.lift .id

variable (κ) in
def proj : 𝒜.Whole →+ κ → L.M := (𝒜.exists_app .id).choose

variable (T) in
def run : 𝒜.Whole →+ 𝒜.Whole := (𝒜.exists_run T).choose

variable (f) in
def smul : 𝒜.Whole →+ 𝒜.Whole := 𝒜.run fun i p => f i * p

theorem exists_emb (y : 𝒜.Whole) : ∀ᶠ n in atTop, ∃ x, 𝒜.emb (Fin n) x = y := 𝒜.exists_mk y

private theorem run_mk (s : IsOper R S) (h : IsOper R T) (x : κ → L.M) : 𝒜.run S (𝒜.lift h x) = 𝒜.lift (s.comp h) x := (𝒜.exists_run S).choose_spec s h x

private theorem proj_mk (h : IsOper R T) (x : κ → L.M) : 𝒜.proj κ' (𝒜.lift h x) = 𝒜.oper κ κ' T x := (𝒜.exists_app .id).choose_spec h x

theorem proj_run (h : IsOper R T) (x) : 𝒜.proj κ' (𝒜.run T (𝒜.emb κ x)) = 𝒜.oper κ κ' T x := by rw [emb, 𝒜.run_mk h, proj_mk]

theorem run_run (h : IsOper R S) (h' : IsOper R T) (y) : 𝒜.run S (𝒜.run T y) = 𝒜.run (fun i p => S i (T i p)) y := by
  obtain ⟨n, x, rfl⟩ := (𝒜.exists_mk y).exists; rw [𝒜.run_mk h', 𝒜.run_mk h, 𝒜.run_mk (h.comp h')]

@[simp] theorem run_id (y) : 𝒜.run (fun _ p => p) y = y := by obtain ⟨n, x, rfl⟩ := (𝒜.exists_mk y).exists; rw [𝒜.run_mk .id]

theorem run_eq_of_oper (h : IsOper R S) (h' : IsOper R T) (e : ∀ n k, 𝒜.oper (Fin n) (Fin k) S = 𝒜.oper _ _ T) (y) : 𝒜.run S y = 𝒜.run T y := by
  obtain ⟨n, x, rfl⟩ := (𝒜.exists_mk y).exists
  rw [𝒜.run_mk h, 𝒜.run_mk h']; exact Subtype.ext (funext fun k => congr($(e n k) x))

theorem run_congr (h : IsOper R S) (h' : IsOper R T) (e : ∀ᶠ i in τ.𝒰, ∀ p, S i p = T i p) (y) : 𝒜.run S y = 𝒜.run T y :=
  𝒜.run_eq_of_oper h h' (fun _ _ => 𝒜.oper_congr h e) y

theorem run_add (h : IsOper R S) (h' : IsOper R T) (y) : 𝒜.run (fun i p => S i p + T i p) y = 𝒜.run S y + 𝒜.run T y := by
  obtain ⟨n, x, rfl⟩ := (𝒜.exists_mk y).exists
  rw [𝒜.run_mk h, 𝒜.run_mk h', 𝒜.run_mk (h.add h')]; exact Subtype.ext (funext fun k => congr($(𝒜.oper_add (κ' := Fin k) h h') x))

theorem emb_oper (h : IsOper R T) (d : Q.Fits κ κ' T) (x) : 𝒜.emb κ' (𝒜.oper κ κ' T x) = 𝒜.run T (𝒜.emb κ x) := by
  rw [emb, emb, 𝒜.run_mk h]; exact Subtype.ext (funext fun _ => 𝒜.oper_oper_of_fits .id h d x)

theorem emb_oper_of_le (h : IsOper R T) (d : ∀ i p, (T i p).degree ≤ p.degree) (x) : 𝒜.emb κ (𝒜.oper κ κ T x) = 𝒜.run T (𝒜.emb κ x) :=
  𝒜.emb_oper h (Q.fits_of_le d le_rfl) x

theorem emb_proj (y) : 𝒜.emb κ (𝒜.proj κ y) = 𝒜.run (fun i p => p %ₘ X ^ (Nat.card κ * Q i)) y := by
  obtain ⟨n, x, rfl⟩ := (𝒜.exists_mk y).exists
  rw [proj_mk, 𝒜.run_mk (.cut _)]; exact Subtype.ext (funext fun _ => 𝒜.oper_oper_cut .id .id x)

@[simp] theorem proj_emb [Ranked L] (x) : 𝒜.proj κ (𝒜.emb κ x) = x := by simp [emb, proj_mk]

theorem emb_injective [Ranked L] : Function.Injective (𝒜.emb κ) := Function.LeftInverse.injective 𝒜.proj_emb

theorem smul_smul (p : IsPoly R f) (q : IsPoly R g) (y) : 𝒜.smul f (𝒜.smul g y) = 𝒜.smul (fun i => f i * g i) y := by
  simp only [smul, 𝒜.run_run (.mul p) (.mul q), mul_assoc]

theorem smul_comm (p : IsPoly R f) (q : IsPoly R g) (y) : 𝒜.smul f (𝒜.smul g y) = 𝒜.smul g (𝒜.smul f y) := by
  simp only [𝒜.smul_smul p q, 𝒜.smul_smul q p, mul_comm]

theorem add_smul (p : IsPoly R f) (q : IsPoly R g) (y) : 𝒜.smul (fun i => f i + g i) y = 𝒜.smul f y + 𝒜.smul g y := by
  simp only [smul, add_mul, 𝒜.run_add (.mul p) (.mul q)]

@[simp] theorem one_smul (y) : 𝒜.smul (fun _ => 1) y = y := by simp [smul]

theorem smul_congr (p : IsPoly R f) (e : ∀ᶠ i in τ.𝒰, f i = g i) (y) : 𝒜.smul f y = 𝒜.smul g y :=
  𝒜.run_congr (.mul p) (.mul (p.congr e)) (e.mono fun _ e _ => by rw [e]) y

theorem run_smul (h : IsOper R T) (p : IsPoly R f) (q : IsPoly R g) (e : ∀ᶠ i in τ.𝒰, ∀ p, T i (f i * p) = g i * T i p) (y) :
    𝒜.run T (𝒜.smul f y) = 𝒜.smul g (𝒜.run T y) := by
  rw [smul, smul, 𝒜.run_run h (.mul p), 𝒜.run_run (.mul q) h]; exact 𝒜.run_congr (h.comp (.mul p)) ((IsOper.mul q).comp h) e y

theorem smul_kills [Ranked L] {d} (k : 𝒜.Kills d) (y) : 𝒜.smul (fun i => C (d i)) y = 0 := by
  have := 𝒜.run_eq_of_oper (IsOper.id.add (.mul (.const k.1))) .id (fun _ _ => 𝒜.oper_eq_of_kills k .id .id (.of_forall fun _ _ => rfl)) y
  rwa [𝒜.run_add .id (.mul (.const k.1)), add_eq_left] at this

abbrev ideal (f : τ → Qbar[X]) : AddSubgroup 𝒜.Whole := (𝒜.smul f).range

theorem smul_mem_ideal (p : IsPoly R f) (q : IsPoly R g) {y} : y ∈ 𝒜.ideal g → 𝒜.smul f y ∈ 𝒜.ideal g
  | ⟨w, e⟩ => ⟨_, e ▸ 𝒜.smul_comm q p w⟩

theorem ideal_mul_le (p : IsPoly R f) (q : IsPoly R g) : (𝒜.ideal fun i => f i * g i) ≤ 𝒜.ideal f := fun _ ⟨w, e⟩ => ⟨_, e ▸ 𝒜.smul_smul p q w⟩

variable (q : IsMonic R Q m t)
include q

theorem run_mem_ideal (h : IsOper R T) (d : ∀ᶠ i in τ.𝒰, ∀ p, m i ∣ T i p) (y) : 𝒜.run T y ∈ 𝒜.ideal m :=
  ⟨_, (𝒜.run_run (.mul q.poly) (q.quo.comp h) y).trans (𝒜.run_congr ((IsOper.mul q.poly).comp (q.quo.comp h)) h
    (d.mono fun i d p => by obtain ⟨g, e⟩ := d p; rw [e, mul_divByMonic_cancel_left _ (q.monic i)]) y)⟩

theorem ideal_le_of_dvd (p : IsPoly R f) (d : ∀ᶠ i in τ.𝒰, m i ∣ f i) : 𝒜.ideal f ≤ 𝒜.ideal m :=
  fun _ ⟨w, e⟩ => e ▸ 𝒜.run_mem_ideal q (.mul p) (d.mono fun _ d _ => d.mul_right _) w

theorem sub_rem_mem (y) : y - 𝒜.run (fun i p => p %ₘ m i) y ∈ 𝒜.ideal m := by
  have := 𝒜.run_add (IsOper.id.sub q.rem) q.rem y
  simp only [sub_add_cancel, run_id] at this
  rw [sub_eq_of_eq_add this]
  exact 𝒜.run_mem_ideal q (IsOper.id.sub q.rem) (.of_forall fun i p => dvd_sub_comm.1 (dvd_modByMonic_sub ..)) y

theorem emb_mem_ideal [Ranked L] {x} : 𝒜.emb κ x ∈ 𝒜.ideal m ↔ x ∈ (𝒜.rem κ m).ker := by
  rw [Lin.Map.mem_preimage, Lin.Sub.mem_bot, ← map_eq_zero_iff _ 𝒜.emb_injective, rem, 𝒜.emb_oper_of_le q.rem fun _ _ => degree_modByMonic_le_left]
  refine ⟨fun ⟨w, e⟩ => ?_, fun e => by simpa [e] using 𝒜.sub_rem_mem q (𝒜.emb κ x)⟩
  have := 𝒜.run_add .zero .zero w
  rw [← e, smul, 𝒜.run_run q.rem (.mul q.poly)]
  simpa [self_mul_modByMonic (q.monic _)] using this

end Acts
end RankTwoForms.Planes
