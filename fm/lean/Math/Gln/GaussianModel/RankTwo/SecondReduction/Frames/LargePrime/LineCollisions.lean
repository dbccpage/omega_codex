import Gln.GaussianModel.RankTwo.SecondReduction.Frames.LatticeLeafDensity
import Gln.GaussianModel.RankTwo.SecondReduction.Orbits.LargePrime.Polynomials

noncomputable section
namespace RankTwoForms.Points.Far
open GaussianFoundations GaussianFoundations.Galois Maass Planes Filter Polynomial Topology RankTwoForms.Integers RankTwoForms.Integers.Orbits ValuedField Grid.Action
open GaussianFoundations.Motives (Qbar)

variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} {κ κ' : Type} [Finite κ] [Finite κ']

def _root_.RankTwoForms.Planes.Frame.collision (Φ : Frame W (.N τ)) (κ : Type) [Finite κ] (p : RayPrime) (A : ℕ → L.Sub Unit) (D : ℕ →₀ ℝ) : L.Sub κ :=
  D.support.inf fun k => (Φ.rem κ ((Width.N τ).root (intEmb p.gen * k) (D k))).ker ⊔ (A k).pow κ

theorem _root_.RankTwoForms.Planes.Frame.on_collision (Φ : Frame W (.N τ)) {S} {A : ℕ → L.Sub Unit} {D} (o : ∀ k, On S (A k)) (z : 0 ≤ D) (p) :
    On (Φ.sites ∪ S) (Φ.collision κ p A D) := Class.finsetInf _ fun k _ =>
  Class.sup _ (On.inl (Class.HasMap.preimage (Φ.on_oper (IsMonic.root (.adm _) (z k)).rem) (Class.bot _))) (Class.pow _ (On.inr (o k)))

variable [Sheaves L] [Places L] (F : Far W) [F.Principal]

def primeLevel (p : RayPrime) : ℕ+ := ⟨p.1, p.2.pos⟩

abbrev primeScale : Scale := along τ (F.𝒰.map F.p) primeLevel

abbrev PrimeInt : (F.primeScale → Qbar) → Prop := Along (F.𝒰.map F.p) primeLevel fun p => W.Integral (W.primes.div p)

abbrev primeWidth : Width F.primeScale := widthAlong _ _ (fun _ => .N τ) (Scale.Poly.N.mono (.of_forall fun i => Nat.le_mul_of_pos_left _ i.1.2.pos))

instance (𝒰 : Ultrafilter RayPrime) (h) : (widthAlong 𝒰 primeLevel (fun _ => .N τ) h).Linear := ⟨1, .of_forall fun i => (Nat.le_mul_of_pos_left _ i.1.2.pos).trans (one_mul _).ge⟩

theorem entries_prime {ι : F.primeScale → Type} {a : ∀ i, Matrix (ι i) (ι i) Qbar} (h : Entries F.PrimeInt a) :
    ∀ᶠ i in F.𝒰, Entries (W.Integral (W.primes.div (F.p i))) fun n => a (F.p i, n) := have := entries_along.1 h; this

structure PrimePolys (Φ : Frame W (.N τ)) extends Ordinary F.primeWidth F.PrimeInt F.K where
  sites_eq : sites = Φ.sites
  graph_oper {κ κ' : Type} [Finite κ] [Finite κ'] {T} : IsOper F.PrimeInt T →
    (toActs.oper κ κ' T).graph = F.limit.lim fun i => (Φ.oper κ κ' fun n => T (F.p i, n)).graph
  act_ball {θ} : 0 ≤ θ → (act fun i => intEmb i.1.gen ^ F.primeWidth.len θ i • 1).act (ball 0) = ball θ

theorem primeInt_pow {c : RayPrime → Qbar} (h : ∀ᶠ i in F.𝒰, Powers (W.Integral (W.primes.div (F.p i))) (c (F.p i))) {n} (s : Short n) :
    F.PrimeInt fun i => c i.1 ^ n i := ((eventually_map.2 h).and (short_at s)).mono fun p (h : Powers _ (c p) ∧ _) => h.1 h.2

theorem prime_pow {F : Far W} [F.Principal] {n} (s : Short n) : F.PrimeInt fun i => intEmb i.1.gen ^ n i :=
  F.primeInt_pow (c := fun p => intEmb p.gen) F.gen_mem s

theorem act_gen_ball (𝒜 : Ordinary F.primeWidth F.PrimeInt F.K) {n} (s : Short n) :
    (𝒜.act fun i => intEmb i.1.gen ^ n i • 1).act (ball 0) = (𝒜.act fun i => ((i.1 : ℕ) : Qbar) ^ n i • 1).act (ball 0) := by
  have int (c) (h) := Entries.scalar (ι := fun i => Fin (F.primeWidth i)) (F.primeInt_pow (c := c) h s)
  have le (c d : RayPrime → Qbar) (z : ∀ p, d p ≠ 0) (h : (fun i => d (F.p i)) ∈ F.integralSequences) (k : (fun i => c (F.p i) / d (F.p i)) ∈ F.integralSequences) :
      (𝒜.act fun i => c i.1 ^ n i • 1).act (ball 0) ≤ (𝒜.act fun i => d i.1 ^ n i • 1).act (ball 0) := by
    have e := 𝒜.act_mul (int d h) (int (c / d) k)
    simp only [smul_mul_smul_comm, mul_one, ← mul_pow, Pi.div_apply, mul_div_cancel₀ _ (z _)] at e
    rw [e, act_mul]; exact act_mono _ (act_le_ball (𝒜.red_act (int (fun p => c p / d p) k)) le_rfl)
  exact (le (intEmb ·.gen) (·.1) (fun p => Nat.cast_ne_zero.2 p.2.ne_zero) (Eventually.of_forall fun _ => .nat _) F.gen_div_mem).antisymm
    (le (·.1) (intEmb ·.gen) intEmb_gen_ne_zero F.gen_mem F.div_gen_mem)

instance (Φ : Frame W (.N τ)) : Nonempty (F.PrimePolys Φ) := by
  let U : Acts F.primeWidth F.PrimeInt _ := actsAlong _ (fun _ _ h => h.adm) fun _ => Φ.toActs
  let x := F.limit.point.comp (FieldUltraproduct.reindex (fun _ => L) (𝒰 := F.𝒰.map F.p) (𝒱 := F.𝒰) (f := F.p) tendsto_map).toPoint
  have e {κ κ' : Type} [Finite κ] [Finite κ'] (f : RayPrime → L.Map κ κ') : x (ultralimitMap _ f).graph = F.limit.lim fun i => (f (F.p i)).graph := by
    rw [← ultralimit_graph]; exact congrArg F.limit.point.toFun (FieldUltraproduct.reindex_ultralimit ..)
  have u (a) : x (U.act a).graph = F.limit.lim fun i => (Φ.act fun n => a (F.p i, n)).graph := e _
  have : ∀ {ι : Type} [Finite ι] (X : RayPrime → L.Sub ι), HasLim fun i => X (F.p i) := fun X =>
    have ⟨_, c, o⟩ := HasLim.out (K := fun _ => L) (X := X); .of_on c fun _ => o _
  have t (a) (h : Entries F.PrimeInt a) : (ValuedField.red (x (U.act a).graph)).map .fst = ⊤ := by
    have := this fun p => (Φ.act fun n => a (p, n)).graph
    refine eq_of_le_of_rk_le le_top (u a ▸ F.limit.le_rk_map_red_iff.2 fun θ p ε z => ((ord_pos F).and (F.entries_prime h)).mono fun i ⟨o, h⟩ => ?_)
    rw [testAt_eq_redAt Rows.power_one_nonneg o p, ← Φ.graph_modAt Rows.power_one_nonneg o (mul_pos o p) (h.mono fun _ h => h.of_le_smul Rows.power_one_nonneg (power_eq W _ 1).le)]
    simpa using z.le
  obtain ⟨𝒜, a⟩ := exists_acts_spec (φ := x.toSpec) U fun a h => red_eq_top.1 (top_unique (t a h ▸ Lax.map_le ..))
  obtain ⟨ℬ, b⟩ := exists_acts_spec (φ := (ValuedField.red (K := F.K)).toSpec) 𝒜 fun c h => a h ▸ t c h
  refine ⟨⟨𝒜, ℬ, Φ.sites, Φ.finite.countable, fun {c} h => ?_, b⟩, rfl, fun t => ?_, fun {θ} z => (F.act_gen_ball _ (F.primeWidth.short_len θ)).trans ?_⟩
  · have := this fun p => (Φ.act fun n => c (p, n)).graph
    rw [Class.HasMap, ← a h]
    exact u c ▸ F.limit.on_lim ((F.entries_prime h).mono fun i h => Φ.on_act h.adm)
  · refine (spec_op (φ := x.toSpec) a _ _ t.block).symm.trans (?_ : x (U.oper _ _ _).graph = _)
    rw [actsAlong_oper, e]
  · obtain ⟨f, k⟩ := (Laurent.Op.exists_graph (Γ := (𝒜.act fun i => ((i.1 : ℕ) : Qbar) ^ F.primeWidth.len θ i • 1).graph)).2 (by simp)
    have := this fun p => (Φ.act fun n => ((p : ℕ) : Qbar) ^ ⌊θ * τ.N n⌋₊ • 1).graph
    have p := F.primeInt_pow (c := (·.1)) (.of_forall fun _ => .nat _) (F.primeWidth.short_len θ)
    rw [← image_scalar F (fun _ => Φ) (fun _ => rfl) z (f := f) ⟨k.trans ((a (.scalar p)).symm.trans (u _))⟩, Component.opImage, k, act_eq_relImage]

variable {F} {Φ : Frame W (.N τ)}

theorem relations_eq_lim {σ : Scale} {Q : Width σ} {R} [PolyClosed R] [Q.Linear] {𝒜 : Ordinary Q R F.K} {x : Row ℕ 𝒜} (s : 𝒜.sites = Φ.sites)
    (e : ∀ k, ∀ ε ≥ 0, (𝒜.rem κ (x.root k ε)).graph = F.limit.lim fun i => (Φ.rem κ ((Width.N τ).root (intEmb (F.p i).gen * k) ε)).graph)
    {S : Set Site} (c : S.Countable) (d : Disjoint Φ.sites S) {A : F.I → ℕ → L.Sub Unit} (o : ∀ i k, On S (A i k)) {D} (z : 0 ≤ D) (l : mass D ≤ Nat.card κ) :
    x.relations κ (fun k => F.limit.lim (A · k)) D = F.limit.lim fun i => Φ.collision κ (F.p i) (A i) D := by
  have m (i k) := IsMonic.root (Q := .N τ) (.adm (intEmb (F.p i).gen * (k : ℕ))) (z k)
  obtain ⟨V, v⟩ : ∃ V : F.I → ℕ → L.Sub κ, ∀ i (k : ℕ), (Φ.rem κ ((Width.N τ).root (intEmb (F.p i).gen * k) (D k))).ker = V i k := ⟨_, fun _ _ => rfl⟩
  have oV (i k) : On Φ.sites (V i k) := v i k ▸ Class.HasMap.preimage (Φ.on_oper (m i k).rem) (Class.bot _)
  have (k : ℕ) : HasLim (A · k) := .of_on c (o · k)
  have (k : ℕ) : HasLim (V · k) := .of_on Φ.finite.countable (oV · k)
  have (t : Finset ℕ) : HasLim fun i => t.inf fun k => V i k ⊔ (A i k).pow κ :=
    .of_on (Φ.finite.countable.union c) fun i => Class.finsetInf _ fun k _ => Class.sup _ (On.inl (oV i k)) (Class.pow _ (On.inr (o i k)))
  have oA (k) : On 𝒜.sitesᶜ (F.limit.lim (A · k)) := s ▸ On.compl (F.limit.on_lim (.of_forall (o · k))) d
  have eq (k) := F.limit.lim_sup_pow d (.of_forall (oV · k)) (.of_forall (o · k))
  have one (k) : (F.limit.lim fun i => V i k ⊔ (A i k).pow κ) ≤ 𝒜.cond κ (x.root k (D k)) (F.limit.lim (A · k)) := by
    have : HasLim fun i => (Φ.rem κ ((Width.N τ).root (intEmb (F.p i).gen * (k : ℕ)) (D k))).graph := .of_on Φ.finite.countable fun i => Φ.on_oper (m i k).rem
    have a : F.limit.lim (V · k) ≤ (𝒜.rem κ (x.root k (D k))).graph.comap .inl :=
      e k _ (z k) ▸ F.limit.lim_le_comap (.of_forall fun i => (v i k).ge.trans (Lin.Sub.relPreimage_bot _).le)
    rw [eq]
    exact sup_le (a.trans ((Lin.Sub.relPreimage_bot _).ge.trans (Lin.Map.preimage_mono _ bot_le))) fun _ h =>
      Lin.Map.mem_preimage.2 (𝒜.oper_mem (x.isMonic_root k (z k)).rem (𝒜.stable (oA k)) h)
  have big (k) : Nat.card κ - D k * (1 - rk (F.limit.lim (A · k))) ≤ rk (F.limit.lim fun i => V i k ⊔ (A i k).pow κ) := by
    have a : rk (F.limit.lim (V · k)) = Nat.card κ - D k := F.limit.rk_lim_eq <| tendsto_const_nhds.congr fun i => by
      rw [← v, ← Φ.rk_multiples (m i k) ((le_mass z k).trans l) le_rfl, Acts.multiples, Φ.polys_eq_top le_rfl, top_inf_eq]
    rw [eq, rk_sup_pow (F.limit.indep_lim d (.of_forall (oV · k)) (.of_forall (o · k))), a]
    linarith
  simp only [Frame.collision, v]
  suffices h : ∀ t : Finset ℕ, (F.limit.lim fun i => t.inf fun k => V i k ⊔ (A i k).pow κ) ≤ (t.inf fun k => F.limit.lim fun i => V i k ⊔ (A i k).pow κ) ∧
      Nat.card κ - ∑ k ∈ t, D k * (1 - rk (F.limit.lim (A · k))) ≤ rk (F.limit.lim fun i => t.inf fun k => V i k ⊔ (A i k).pow κ) from
    (eq_of_le_of_rk_le ((h _).1.trans (Finset.inf_mono_fun fun k _ => one k)) ((x.rk_relations oA z l).trans_le (h _).2)).symm
  intro t
  induction t using Finset.cons_induction with
  | empty => simp
  | cons k t _ ih =>
    simp only [Finset.inf_cons, Finset.sum_cons]
    refine ⟨(F.limit.lim_inf_le ..).trans (inf_le_inf_left _ ih.1), ?_⟩
    linarith [ih.2, big k, le_of_tendsto_of_tendsto' ((F.limit.tendsto_rk fun i => V i k ⊔ (A i k).pow κ).add
      (F.limit.tendsto_rk fun i => t.inf fun k => V i k ⊔ (A i k).pow κ))
        ((F.limit.tendsto_rk fun i => (V i k ⊔ (A i k).pow κ) ⊓ t.inf fun k => V i k ⊔ (A i k).pow κ).const_add (Nat.card κ : ℝ))
          fun _ => (rk_sup_add_inf ..).ge.trans (add_le_add_left (rk_le_card _) _)]

namespace PrimePolys
variable (P : F.PrimePolys Φ)

theorem int_pow (c : Qbar) {n} (s : Short n) : F.PrimeInt fun i => c ^ n i := F.primeInt_pow (c := fun _ => c) (F.const_mem c) s

theorem act_mul_pow (c : Qbar) {n} (s : Short n) :
    (P.act fun i => (intEmb i.1.gen * c) ^ n i • 1) = (P.act fun i => intEmb i.1.gen ^ n i • 1) * P.act fun i => c ^ n i • 1 := by
  simpa only [smul_mul_smul_comm, mul_one, ← mul_pow] using P.act_mul (.scalar (prime_pow s)) (.scalar (int_pow c s))

theorem mul_pow_int (c : Qbar) {n} (s : Short n) : F.PrimeInt fun i => (intEmb i.1.gen * c) ^ n i := by
  simpa only [mul_pow] using RingClosed.mul (prime_pow s) (int_pow c s)

@[simps] def row : Row ℕ P.toOrdinary where
  pt k i := intEmb i.1.gen * k
  powers _ _ := mul_pow_int _
  small k θ p := by
    have s := F.primeWidth.short_len θ
    have e := fib_image_ball (P.red_act (.scalar (mul_pow_int k s)))
    have l := (act_mono _ (act_le_ball (P.red_act (.scalar (int_pow k s))) le_rfl)).trans (P.act_ball p.le).le
    rw [← ValuedField.act_mul, ← P.act_mul_pow k s] at l
    exact ⟨mul_pow_int _ s, Lin.Map.ext fun x => Lin.Sub.mem_bot.1 ((e.ge.trans ((Lax.mono fib l).trans (fib_ball p).le)) (Lin.Map.mem_image.2 ⟨x, trivial, rfl⟩))⟩
  apart j k n := (Lin.Map.injective_iff_surjective _ rfl).2 <| by
    have s := Width.Linear.short (Q := F.primeWidth)
    have a := congrArg (span ·) (P.act_ball zero_le_one)
    have b := P.act_mul (.scalar (int_pow (j - k) s)) (.scalar (int_pow (j - k)⁻¹ s))
    simp only [span_act, span_ball, Width.len, one_mul, Nat.floor_natCast] at a
    simp only [smul_mul_smul_comm, mul_one, ← mul_pow, mul_inv_cancel₀ (sub_ne_zero.2 (Nat.cast_injective.ne n) : (j - k : Qbar) ≠ 0), one_pow, one_smul, P.act_one] at b
    simp only [← mul_sub, P.act_mul_pow _ s]
    exact ((Lin.Map.surjective_iff _).2 a).comp fun y => ⟨_, congr($b.symm y)⟩

@[simps] def scaled : Frames.Scaled P.row where
  val i := intEmb i.1.gen
  powers := prime_pow
  act_ball := P.act_ball
  c := Nat.cast
  pt _ _ := rfl
  int := .nat
  distinct _ _ n := ⟨by simpa, fun _ => int_pow _⟩

theorem graph_cut (a) : (P.toActs.cut κ a).graph = F.limit.lim fun _ => (Φ.cut κ a).graph := P.graph_oper (.jet .zero _)

theorem graph_rem (k : ℕ) {ε} (z : 0 ≤ ε) :
    (P.toActs.rem κ (F.primeWidth.root k ε)).graph = F.limit.lim fun _ => (Φ.rem κ ((Width.N τ).root k ε)).graph := by
  rw [Acts.rem, P.graph_oper (IsMonic.root (Q := F.primeWidth) (.nat k) z).rem]; rfl

theorem relations_eq {S : Set Site} (c : S.Countable) (d : Disjoint Φ.sites S) {A : F.I → ℕ → L.Sub Unit} (o : ∀ i k, On S (A i k)) {D} (z : 0 ≤ D)
    (l : mass D ≤ Nat.card κ) : P.row.relations κ (fun k => F.limit.lim (A · k)) D = F.limit.lim fun i => Φ.collision κ (F.p i) (A i) D :=
  relations_eq_lim (x := P.row) P.sites_eq (fun k _ z => by rw [Acts.rem, P.graph_oper (P.row.isMonic_root k z).rem]; rfl) c d o z l

end PrimePolys
end RankTwoForms.Points.Far
