import Gln.GaussianModel.Foundations.Moduli.Defs
import Gln.GaussianModel.Foundations.Integers.Main

noncomputable section
namespace GaussianFoundations.Moduli
open Filter Topology Galois Integers

namespace SpecZ
open Probe RiemannRochFamily Shadow
variable {Z : Flow} {b : Bounds Z} {F : Family Z}

theorem exists_solution (h : Rich b Neutral F.A) (sym : Probe.Symmetric Neutral F.A) (inj : F.A.Injective) (swaps : (Neutral : Class F.L).HasSwaps) :
    ∃ (G : Family Z) (H : G.Solution), F.Derived G ∧ H.Λ.Strict.HasSwaps ∧ Nonempty (Shadow F H.toFamily H.Λ.Strict 0) := by
  obtain ⟨L, _, ⟨Λ⟩⟩ := HasLimits.out (hyperfilter ℕ) (fun _ => F.L) (fun n => Real.exp (-n)) Nat.hyperfilter_le_atTop fun _ => Real.exp_pos _
  obtain ⟨A, t, f⟩ := b.exists_limit Λ (A := fun n z => F.A (z * Z.real (-n))) (C := fun _ => b.height)
    (fun n => by simpa using h.translate (Z.real (-n))) tendsto_const_nhds
  let G : Family Z := ⟨L, A⟩
  have d : F.Derived G := .limit (fun _ => F) G _ Λ (fun _ => .refl) t
  obtain ⟨s⟩ := limit (H := G) (G := fun _ => F) Λ t (fun _ => Shadow.refl F) (fun _ => sym) zero_le_one (by
    simpa [Function.comp_def] using (Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop).mono_left Λ.le_atTop)
  have s := s.neutral h (.limit Λ (fun _ => h) (fun _ => rfl) t) (roomy_constants Λ.constants) Λ.strict_le
  have sym := sym.derived h d
  obtain ⟨H⟩ := RiemannRoch.out G (sym.linear (h.derived d) (h.injective f inj))
  exact ⟨G, H, d, (H.swaps (Λ.hasSwaps_neutral fun _ => swaps)).hasSwaps, limit H.Λ H.to_A
    (fun n => (s.derived h (h.derived d) sym (H.derived_term n)).some) (fun n => sym.derived (h.derived d) (H.derived_term n)) le_rfl (by simp)⟩

theorem exists_curve (h : Rich b Neutral F.A) (sym : Probe.Symmetric Neutral F.A) (inj : F.A.Injective) (swaps : (Neutral : Class F.L).HasSwaps) :
    ∃ (L : Lin) (_ : World L) (φ : Ext F.L L) (c : Curve L Z), φ.Keeps ∧ (Neutral : Class L).HasSwaps ∧ c.A = (fun z => φ (F.A z)) ∧
      (∀ {ι : Type} [Finite ι] {Y : F.L.Sub ι}, Neutral Y → c.C (φ Y)) ∧ (fieldOfConstants c.C).Swaps (fieldOfConstants c.C) := by
  obtain ⟨G, H, d, strict, ⟨s⟩⟩ := exists_solution h sym inj swaps
  have hG := h.derived d
  obtain ⟨c, eC, eA, -⟩ := (sym.derived h d).exists_curve hG (h.injective hG.1 inj) H
  obtain ⟨a, a0, low⟩ := (sym.linear h inj).le_ht
  have rich := h.map s.φ fun _ => s.covers
  obtain ⟨C, σ, hC, -⟩ := GaussianFoundations.Rigidity.out c s.ψ (fun z => s.φ (F.A z)) rich.prices s.equivariant s.neutral_apply rich.bdl ⟨_, rich.ht_le⟩
    ⟨1, s.φ.ht_eq (h.bdl 1) ▸ ((mul_pos a0 (Z.exp_pos 1)).trans_le (low 1 _ (h.bdl 1) (by simpa))).ne'⟩ (by rw [eC, eA]; exact s.twin)
  rw [eC] at hC
  obtain ⟨X, rfl, e, -⟩ := (rich.mono (Q := C.toClass) fun _ _ _ => (hC _).2).exists_curve (h.injective rich.1 inj) σ fun u n g z K k =>
    sym.map h s.φ u n g z K (C.neutral k)
  refine ⟨s.K, _, s.φ, X, s.keeps, s.swaps swaps, e, fun n => (hC _).2 (s.covers n), ?_⟩
  rw [show fieldOfConstants X.C = (fieldOfConstants H.Λ.constants).image ⟨s.ψ, s.equivariant⟩ from SubField.ext fun _ _ => hC]
  exact .image _ (.of_hasSwaps strict)

end SpecZ

variable {L₀ L : Lin} [World L₀] [World L] [Sheaves L] [Places L] {Θ : Theta L₀} {ι : Type} [Finite ι]

variable (Θ L) in
structure SpecZ extends Realisation Θ.cover L where
  code_eq (t) : curve.A t = ext (Θ.A (Flow.line.pos t))
  symmetric : (fieldOfConstants curve.C).Swaps (fieldOfConstants curve.C)

variable [HasCopies L₀]

variable (Θ) in
theorem exists_specZ : ∃ (L : Lin) (_ : World L) (_ : Sheaves L) (_ : Places L), Nonempty (SpecZ L Θ) := by
  obtain ⟨L₁, _, φ, b, keeps, s, lip, rich⟩ := Θ.exists_rich_extension₂ HasCopies.swaps
  obtain ⟨L, _, ψ, c, keeps', s, e, const, symm⟩ := SpecZ.exists_curve (F := ⟨L₁, _⟩) rich
    (fun u _ g z _ n => (Θ.map φ.weak).code.rk_translate g z n u) (Θ.map φ.weak).faithful.injective s
  replace keeps := keeps'.comp keeps
  replace e : c.A = fun t => ψ.comp φ (Θ.A (Flow.line.pos t)) := e
  replace rich : Probe.Rich b c.C.toClass fun t => ψ.comp φ (Θ.A (Flow.line.pos t)) := rich.map ψ fun _ => const
  have k {ι : Type} [Finite ι] {X : L₀.Sub ι} (n : Neutral X) : c.C (ψ.comp φ X) := const (φ.neutral_iff.2 n)
  generalize ψ.comp φ = j at *
  have code t : j (Θ.A t) = c.A (Flow.line.real t) := by simp [e]
  have alg : Θ.field ≤ .preimage j.toFieldEmbedding ⟨c.Alg, c.closed_alg, fun _ _ => c.alg_perm.2⟩ :=
    fieldOf_le.2 ⟨fun _ _ _ n => c.alg_of_const (k n), by simp [code]⟩
  exact ⟨L, _, _, _, ⟨⟨j, keeps, s, c, k, fun m => alg m, ⟨_, Θ.mem 0, fun z => by rw [Θ.cover.act_theta, zero_add, e]⟩,
    fun t => code t ▸ c.off _, ⟨b, lip, rich⟩, by simpa only [code, Flow.line.real_pos] using c.exists_generic⟩, congrFun e, symm⟩⟩

namespace SpecZ
variable (R : SpecZ L Θ)

theorem zeros : R.curve.Zeros := (R.curve.hasZeros (Join.weilBound ℚ).zeta).out (R.arithmetic Flow.line.lie)

abbrev smooth : SmoothCurve L := ⟨R.curve, R.symmetric, R.zeros.binomial⟩

abbrev primes : PrimeDivisors L Nat.Primes := R.ext.weak.primes Θ.primes

theorem likely_length : ∀ᶠ x in likely R.primes, Flow.line.HasLength (R.curve.stab x.2) (Real.log x.1) :=
  (R.likely_periodic Flow.line.lie R.zeros).mono fun _ ⟨v, e, l⟩ => by rw [← e, ← l, v.stab_eq]; exact Flow.hasLength_zpowers v.pos

theorem hasChar : ∀ᶠ p in atTop, p.Prime → R.smooth.HasChar p :=
  (eventually_prime (exists_of_likely R.likely_length)).mono fun _ h prime => ⟨prime, (h prime).imp fun _ h => ⟨1, by simpa using h⟩⟩

theorem flow_ext {X : L₀.Sub ι} (m : Θ.field X) (ξ) : R.smooth.flow ξ (R.ext X) = R.ext (Θ.cover.act (Flow.line.real ξ) X) := R.tr_ext m _

theorem field_eq : R.smooth.field = R.smooth.consts ⊔ Θ.field.image R.ext.toFieldEmbedding :=
  le_antisymm (R.curve.alg_le (SubField.closed _) (fun _ _ _ => SubField.sup_left (F := R.smooth.consts)) fun g _ =>
    SubField.perm_mem _ g (SubField.sup_right ⟨_, Θ.mem _, (R.code_eq _).symm⟩)) (sup_le R.smooth.consts_le ((SubField.gc _).l_le fun _ _ _ => R.alg))

theorem theta_le {M : SubField L₀} (lt : constants L₀ < M) (le : M ≤ Θ.field) (flow : ∀ ξ, M ≤ into (Θ.cover.act (Flow.line.real ξ)) M) : Θ.field ≤ M :=
  have ⟨_, cl⟩ := LowTwists.closure Θ Θ.cover.toAbove
  have : Finite Flow.line.ker := @Finite.of_subsingleton _ ⟨fun a b => Subtype.ext (Flow.line.ext (a.2.trans b.2.symm))⟩
  Θ.cover.theta_le cl lt le fun _ _ ξ _ m => (flow ξ m).2

end SpecZ
end GaussianFoundations.Moduli
