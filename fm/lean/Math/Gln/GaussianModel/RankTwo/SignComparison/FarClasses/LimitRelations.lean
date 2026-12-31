import Gln.GaussianModel.RankTwo.SignComparison.FarClasses.AbsorbingSystemLayer
import Gln.GaussianModel.RankTwo.SignComparison.FarClasses.CutValues
import Gln.GaussianModel.RankTwo.SignComparison.Cuts.Model.RelationMultiplication
import Gln.GaussianModel.RankTwo.Heights.CompleteSystems.Modules.LatticeLimit
import Gln.GaussianModel.RankTwo.SignComparison.Twist.NearLegPoints

noncomputable section
namespace RankTwoForms.Same.Side
open GaussianFoundations GaussianFoundations.Galois Maass Planes Points Lin.Sub ValuedField Congruence Descent Heights.Complete Filter Topology Set
open Heights (Space)

section
variable {K : Lin} [Tensor K] [ValuedField K] {P : Type} {𝓢 : Component.Surface K P} {y : Frame K P × K.Mod Unit} {M W : Space K P} {n : ℕ} {θ Θ Λ k v ε e b : ℝ}

def AllCopies (p : Frame K P × K.Mod Unit → Prop) (y : Frame K P × K.Mod Unit) : Prop :=
  ∀ g (U : Set Site), U.Countable → y.1.sites ⊆ U → p (⟨Space.move g { y.1.toSpace with sites := U }, y.1.κ⟩, move g y.2)

theorem AllCopies.exists_off {p} {T : Set Site} (h : AllCopies p y) (c : T.Countable) (s : y.1.sites.Countable) : ∃ y, Off T y ∧ p y :=
  let ⟨_, u, o⟩ := exists_lies y.2; let ⟨g, d⟩ := Site.exists_disjoint (u.union s) c
  ⟨_, ⟨by exact d, by exact Lies.image (Lies.inl o) g⟩, h g _ (u.union s) subset_union_right⟩

theorem hullAt_copy {T V Ψ Λs m} (h : Based 𝓢.g T V Ψ Λs m v θ ε y.1 y.2 n M) (x : y.1.Valid) (p : 0 < θ) (pv : 0 < v) (e0 : 0 ≤ ε) (small : ε ≤ e)
    (late : AllCopies (fun y => y.2 ≤ y.1.lat ∧ y.1.share 𝓢.g (fun _ => k) y.2 ≤ e * θ ∧ (1 - e) * θ * v ≤ y.1.hull 𝓢 (k + θ) v y.2) y) (w : W.Valid)
    (l : θ ≤ Θ) (q : 0 ≤ Λ) (all : AllCopies (fun y => Off W.sites y → padHull 𝓢 W (k + Θ) Λ y ≤ Θ * b) y) :
    (W.toSample₂ * M.toSample₂).hullAt 𝓢.g Θ (Λ * y.1.κ) ≤ (b + 5 * e * Λ) * (y.1.κ * M.rank * W.rank) := by
  obtain ⟨U, c, o, sub, sub'⟩ : ∃ U : Set Site, U.Countable ∧ Lies U y.2 ∧ y.1.sites ⊆ U ∧ M.sites ⊆ U :=
    let ⟨_, c, o⟩ := exists_lies y.2; ⟨_, c.union (x.countable.union h.countable), Lies.inl o, by grind, by grind⟩
  obtain ⟨g, d⟩ := Site.exists_disjoint c w.countable
  obtain ⟨i, deep, lo⟩ := late g U c sub
  let X : Frame K P := ⟨Space.move g { y.1.toSpace with sites := U }, y.1.κ⟩
  have v : X.Valid := ⟨valid_move g ⟨c, On.mono x.source_on sub, fun z => On.mono (x.kernel_on z) sub, x.rank_eq, x.rank_pos⟩, x.κ_pos⟩
  have off : Off W.sites (X, move g y.2) := ⟨d, Lies.image o g⟩
  have := hullAt_le (h.move (X' := X) g rfl rfl fun _ => rfl) v i p pv e0 small deep lo w (d.mono_right (image_mono sub')) off l q
  rw [samp_move_eq_of_valid g h.1] at this
  exact this.trans (mul_le_mul_of_nonneg_right (add_le_add ((div_le_iff₀' (p.trans_le l)).2 (all g U c sub off)) le_rfl)
    (mul_pos (mul_pos x.κ_pos h.rank_pos) w.rank_pos).le)

end

variable {τ : Scale} {L Ω : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L} {Θ : Integers.Theta L} [Tensor Ω] [GaussianFoundations.Complete Ω]
  {S : GenericSurface Ω} {C : Coordinate W} {R : S.Realises C} (ℋ : Huge L S) {H : ℝ → ℝ} {φ : Lattices.Lat → ℝ} {v : ℝ} {F : FarLegs R Θ H} (𝒦 : Kinds φ) (θ : ℕ → ℝ)
  (y : ℕ → Frame ℋ.K ℋ.Q.P × ℋ.K.Mod Unit) (M : DegreeOneModuleWithFarModel F.toCoeff v)

abbrev _root_.RankTwoForms.Congruence.Kinds.logLeg (k : ℕ) (t : LegTurn) : LogLeg := (Real.log (𝒦.r k ^ 2), t)

structure SharpLimit extends ℋ.Limit 𝒦 y M where
  s_eq (i) : s i = 𝒦.r (k i) ^ 2
  le_θ (i) : δ i ≤ θ (k i)
  plain : ℕ → Space ℋ.K ℋ.Q.P
  isLimit : IsLimit M.Y (plain <| k ·)
  tendsto_unit : Tendsto (fun i => 𝒦.r (k i) ^ 2 * (y (k i)).1.κ * (plain (k i)).rank) F.𝒰 (𝓝 M.Y.unit)
  of_takes {J : M.K.k.Sub Unit} {A d} : valued.stages.Takes isLimit.target.reduce J A d → M.M.Takes J A d
  multiplies : M.M.Multiplies
  flat : M.M.HasHull M.Y.unit⁻¹ M.Y.unit⁻¹
  values {A : Ω.Sub Unit} {a : F.I → _} {u} : Tendsto u F.𝒰 (𝓝 t) → (∀ i, (ℋ.Q.leg (.exp (𝒦.logLeg (k i) (u i)))).Values ℋ.surface.g (fnOver S (legEmb S ℋ.f (.exp (𝒦.logLeg (k i) (u i)))) A) (a i)) →
    valued.Values A a
  dim : ∀ ε > 0, ∀ᶠ i in F.𝒰, ℋ.frames.dim (𝒦.kind (k i)) (θ (k i)) ≤ (M.Y.unit⁻¹ + ε) * 𝒦.r (k i) ^ 2
  hull : ∀ ε > 0, ∀ᶠ k in atTop, ∀ V : Space ℋ.K ℋ.Q.P, V.Valid → ∀ D ≥ θ k, ∀ Λ ≥ 0, ∀ b,
    AllCopies (fun y => Off V.sites y → padHull ℋ.surface V ((𝒦.kind k).k + D) Λ y ≤ D * b) (y k) →
      (V.toSample₂ * (plain k).toSample₂).hullAt ℋ.surface.g D (Λ * (y k).1.κ) ≤ (b + ε * Λ) * ((y k).1.κ * (plain k).rank * V.rank)

variable (R Θ) in
def HasSharp : Prop := ∀ φ, IsType φ → (∀ Λ, |φ Λ| ≤ 1 / 2) → ∀ η ∈ Set.Ioc 0 (1 / 8), ∀ g, Tendsto g atTop atTop →
  ∃ (𝒦 : Kinds φ) (θ : ℕ → ℝ) (H : ℝ → ℝ) (𝒴 : ℕ → Set _), (∀ k, θ k ∈ Ioc 0 1) ∧ Tendsto θ atTop (𝓝 0) ∧ (∀ᶠ k in atTop, (𝒦.kind k).Valid) ∧ 𝒦.Slow η g ∧
    (∀ ε > 0, ∀ᶠ σ in atTop, H σ ≤ ((1 + ε) * σ).exp) ∧ (∀ k, 𝒴 k ∈ ℋ.frames.complete (𝒦.kind k)) ∧
    ∀ y : ℕ → _, (∀ k, y k ∈ 𝒴 k) → ∀ F : FarLegs R Θ H, ∃ M : Descent.DegreeOneModuleWithFarModel F.toCoeff (1 - 2 * η - ∫ Λ, φ Λ ^ 2), Nonempty (SharpLimit ℋ 𝒦 θ y M)

namespace SharpLimit
variable {ℋ 𝒦 θ y M} (𝓛 : SharpLimit ℋ 𝒦 θ y M)

theorem exists_takes (tk : Tendsto 𝓛.k F.𝒰 atTop) (pos : ∀ k, 0 < θ k) {Γ : ℕ → ℋ.K.Sub Unit} {B : ℕ → ℋ.Q.P → ℋ.K.Sub Unit} {T U : Set Site} {g : Equiv.Perm Site} {A : Ω.Sub Unit}
    {b : ℕ → ℝ} {Λ h h' : ℝ} (cU : U.Countable) (s : T ⊆ U) (u : (U \ T).Infinite) (d : Disjoint M.Y.sites (g '' U)) (oΓ : ∀ k, On T (Γ k)) (oA : On T A)
    (oB : ∀ k z, On T (B k z)) {w} (turn : Tendsto w atTop (𝓝 𝓛.t))
    (values : ∀ k, letI s := Leg.exp (𝒦.logLeg k (w k)); (ℋ.Q.leg s).Values ℋ.surface.g (fnOver S (legEmb S ℋ.f s) A) (B k)) (p : 0 < Λ)
    (late : ∀ᶠ k in atTop, (y k).1.Valid ∧ AllCopies (Bounded ℋ.surface.g T (Γ k) (B k) ((𝒦.kind k).k + θ k) (Λ * 𝒦.r k ^ 2) (θ k * b k)) (y k))
    (le : ∀ᶠ i in F.𝒰, b (𝓛.k i) ≤ h * 𝒦.r (𝓛.k i) ^ 2) (lt : h < h') :
    letI Γ := perm g (𝓛.valued.lim fun i => Γ (𝓛.k i))
    ∃ J ≤ Γ, ∃ δ, M.M.Takes J (perm g A) δ ∧ exc Γ J + M.Y.unit * Λ * δ ≤ M.Y.unit * h' := by
  obtain ⟨ε, lt, e0, e1⟩ := (Eventually.and (nhdsWithin_le_nhds (ContinuousAt.eventually_lt (f := fun ε => (h + ε * Λ) / (1 - ε)) (g := fun _ => h')
    (by fun_prop (disch := simp)) (by fun_prop) (by simpa))) (Ioo_mem_nhdsGT one_pos)).exists
  choose a values on pad using fun k => exists_pad (Q := ℋ.Q.leg _) (𝓢 := ℋ.surface) (ℋ.generic.twist _) (values k) cU s u (oΓ k) oA (oB k)
  choose! Ψ layer using fun k (q : 0 ≤ Λ * 𝒦.r k ^ 2 * (y k).1.κ) =>
    exists_layers ℋ.surface.g (perm g (Γ k)) (fun z => perm g (a k z) ⊔ (𝓛.plain k).kernel z) (mul_lt_of_lt_one_left (pos k) e1) q
  have : HasLim fun i => Ψ (𝓛.k i) := (exists_lies_family fun k => sub (Ψ k)).elim fun _ h => .of_on h.1 fun i => lies_sub.1 (h.2 _)
  have : HasLim fun i => Γ (𝓛.k i) := .of_on (cU.mono s) fun _ => oΓ _
  let 𝒞 := 𝓛.valued.stages.const
  have rep := 𝒞.relImage (𝓛.valued.rep fun i => Ψ (𝓛.k i)) 𝒞.bot
  have t := 𝒞.exc (𝒞.perm g (𝓛.valued.rep fun i => Γ (𝓛.k i))) rep
  generalize (𝓛.valued.lim fun i => Ψ (𝓛.k i)).relImage ⊥ = J, perm g (𝓛.valued.lim fun i => Γ (𝓛.k i)) = G at *
  have u0 := M.Y.pos; have off := On.compl (On.image (On.mono oA s) g) d
  suffices M.M.Takes J (perm g A) ((M.Y.unit * h' - exc G J) / (M.Y.unit * Λ)) from
    ⟨G ⊓ J, inf_le_left, _, M.M.mono this inf_le_right off (by rw [excess_self₃, add_zero]), by rw [mul_div_cancel₀ _ (by positivity)]; simp⟩
  have tu := 𝓛.tendsto_unit.comp 𝓛.valued.index
  refine 𝓛.of_takes (.intro off rep (fun j => by simp [IsLimit.target, 𝓛.isLimit.source]) (𝓛.valued.stages.value.perm g (𝓛.values (turn.comp tk) fun _ => values _))
    (fun x => On.compl (On.image (Galois.Point.on _ (on ..)) g) d) fun η q => ?_)
  have depth : ∀ᶠ j in 𝓛.valued.l, j.1 ≤ ε * θ (𝓛.k j.2) := by
    rw [𝓛.filter, eventually_depths]
    filter_upwards [Ioo_mem_nhdsGT e0] with t m using .of_forall fun i =>
      (mul_le_mul_of_nonneg_left (𝓛.le_θ i) m.1.le).trans (mul_le_mul_of_nonneg_right m.2.le (pos _).le)
  filter_upwards [(((tu.mul_const h').sub t).div (tu.mul_const Λ) (by positivity)).atMost η q, depth, 𝓛.valued.pos, tu.eventually_const_lt u0,
    𝓛.valued.index.eventually (le.and (tk.eventually (late.and (𝓛.hull ε e0))))] with ⟨δ, i⟩ near depth δ0 unit ⟨le, ⟨x, all⟩, hull⟩
  refine le_trans ?_ near
  have m := 𝓛.isLimit.valid i; have top := 𝓛.isLimit.source i; have dV := d.symm.mono_right (𝓛.isLimit.sites i)
  simp only [Function.comp_apply, Pi.div_apply, Target.share, Target.reduce_ker, Target.reduce_r, IsLimit.target, pow_unit] at unit depth δ0 le x all hull top m dV ⊢
  generalize 𝓛.k i = k at *
  have r0 := m.rank_pos; have s0 := one_pos.trans_le (𝒦.one_le k); have θ0 := pos k; have C0 := four_pos.trans_le (𝒦.le_C k)
  have κ0 : 0 < (y k).1.κ := pos_of_mul_pos_right (pos_of_mul_pos_left unit r0.le) (sq_nonneg _)
  have cost := (layer k (by positivity) δ ⟨δ0, depth⟩).trans (c := 𝒦.r k ^ 2 * (y k).1.κ * (𝓛.plain k).rank * h') <| by
    have := sub_pos.2 e1
    rw [div_le_iff₀ (by nlinarith)]
    refine le_trans (b := (b k + ε * (Λ * 𝒦.r k ^ 2)) * ((y k).1.κ * (𝓛.plain k).rank) * θ k) ?_ (by
      grw [le]; linarith [mul_le_mul_of_nonneg_left ((div_le_iff₀ this).1 (le_of_lt lt)) (mul_pos unit θ0).le])
    obtain full | ⟨V, v, rfl, e, small, sub, bound⟩ := pad k
    · have : 0 ≤ b k := let ⟨_, o, h⟩ := all.exists_off (cU.mono s) x.countable; nonneg_of_mul_nonneg_right (h.nonneg (oΓ k) o (by positivity)) θ0
      exact (ℋ.surface.g.lenHull_le_len (Z := lat (perm g (Γ k))) _ _ fun z => le_sup_of_le_right
        ((lat_le_sub _).trans (sub.mono (le_sup_of_le_left ((perm g).mono (full z)))))).trans (by rw [len_self]; positivity)
    have w := valid_move g v; have := v.rank_pos
    replace hull := hull V v _ le_rfl (Λ * 𝒦.r k ^ 2) (by positivity) (b k / V.rank) fun g U c l o =>
      (bound _ _ _ _ (all g U c l) o (by simp only [Kind.far_k]; positivity) (by positivity)).trans_eq (mul_div_assoc ..)
    rw [← samp_move_eq_of_valid g v, ← Space.toSample_mul w m dV, hullAt_space (w.mul m dV), div_le_iff₀ θ0, Space.vanish,
      show (V.move g * 𝓛.plain k).lat = lat (perm g (Γ k)) by simp [Space.lat, top, e]] at hull
    refine (ℋ.surface.g.lenHull_mono le_rfl le_rfl fun z => ?_).trans (hull.trans ?_)
    · exact sup_le_sup_left (ValuedField.sub.mono (sup_le_sup_right ((perm g).mono (sub z)) _)) _
    rw [mul_comm _ V.rank, ← mul_assoc _ V.rank, add_mul _ _ V.rank, div_mul_cancel₀ _ this.ne']; grw [small, mul_one]
  have sum (z) : redMod δ (perm g (a k z) ⊔ (𝓛.plain k).kernel z) = redMod δ ((𝓛.plain k).kernel z) ⊔ perm g (redMod δ (a k z)) := by
    rw [sup_comm (redMod _ _), ← Galois.Point.map_perm]; exact (redMod_indep δ0 (On.image (on k z) g) (On.compl (m.kernel_on z) dV)).2
  simp only [sum, Galois.Point.map_perm] at cost
  rw [div_le_div_iff₀ r0 (by positivity)]
  linarith [mul_le_mul_of_nonneg_right cost r0.le]

end SharpLimit
end RankTwoForms.Same.Side
