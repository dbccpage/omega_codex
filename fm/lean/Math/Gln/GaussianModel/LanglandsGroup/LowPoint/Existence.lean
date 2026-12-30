import Gln.GaussianModel.LanglandsGroup.LowPoint.LimitOfCopies
import Gln.GaussianModel.LanglandsGroup.Profiles.Main
import Gln.GaussianModel.LanglandsGroup.Profiles.KernelSections
import Gln.GaussianModel.LanglandsGroup.Lattice.LimitExtension
import Gln.GaussianModel.LanglandsGroup.Group.ExtensionInvariance
import Gln.GaussianModel.Foundations.LargeExtensions.Existence.Main
import Gln.GaussianModel.Foundations.Motives.GaloisCurves.ArithmeticCurve

namespace LanglandsGroupTheory
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Rules GaussianFoundations.Integers Filter Low

variable {L D D' L₁ : Lin} [World L] [World D] [World D'] [World L₁] {Z : Flow}

theorem Low.Twists.exists_low [Sheaves L] [Places L] {c : Curve L Z} [MovingDivisors c] [Graphs c] [GraphBoxes c] (T : Twists D c) {𝒰}
    {Λ : ModelUltralimit 𝒰 (fun _ => D) (fun _ => 1) D'} {δ : Ext D D'} (diag : ∀ X : D.Sub Unit, Λ.To (fun _ => X) (δ X)) (arith : c.Arithmetic) (lie : Z.Lie)
    (e : Ext D' L₁) {Θ : Integers.Theta L₁} (M : Cover Θ Z)
    (act : ∀ u {X : L.Sub Unit}, c.Alg X → M.field (e (δ (T.ext X))) ∧ M.act u (e (δ (T.ext X))) = e (δ (T.ext (c.tr u X)))) :
    ∃ S : Low M, ∀ ψ, S.J ψ = e.div (T.divisor Λ ψ) := by
  let frame {k : ℕ} {F : Factor c.square} {g} (width : F.width = k) (copy : ∀ ψ, F.K ψ = perm g (c.kernel k ψ)) :
      Low.Frame M c.square.energy (fun ψ => e.div (T.divisor Λ ψ)) k :=
    { sites := F.sites
      countable := F.countable
      T w := e (δ (T.ext (F.T w)))
      K ψ := e (δ (T.ext (F.K ψ)))
      N ψ := e (T.value Λ (F.K ψ))
      neutral_T w := by simpa using F.neutral_T w
      neutral_N ψ := e.neutral_iff.2 (T.to_value Λ (F.alg_K ψ)).2
      mem_K ψ := (act 1 (F.alg_K ψ)).1
      act_K p u := by rw [(act u (F.alg_K _)).2, ← F.tr_K p]; rfl
      on_T w := by simpa using F.on_T w
      on_K ψ := by simpa using F.on_K ψ
      on_N ψ := e.on_iff.2 (Λ.on_of_to (T.to_value Λ (F.alg_K ψ)).1 fun n => T.ext.on_iff.2
        ((F.on_K ψ).imp fun _ h => ⟨h.1, h.2.1, fun g k => by rw [← c.tr_perm, h.2.2 g k]⟩))
      T_mono _ _ l := by simpa using F.T_mono l
      T_width := by simp [← width, F.T_width]
      rk_T p l := by simpa [width, p] using F.rk_T (l.trans width.ge)
      rk_K p m l := by simp only [← Hom.map_inf, Emb.rk_eq]; simpa [width, m] using F.rk_K_T p (l.trans width.ge)
      rk_N p m l := by rw [← Hom.map_inf, Emb.rk_eq]; simpa [width, m] using T.rk_value F diag p (l.trans width.ge)
      N_sup p q := by
        rw [← Hom.map_inf, (T.to_K Λ F (p.sup q)).unique (((T.to_K Λ F p).inf (T.to_K Λ F q)).congr (.of_forall fun n => ?_))]
        rw [← Hom.map_inf, ← F.K_sup (p.shift _) (q.shift _)]; rfl
      ht_K {β w} (fin : c.square.Fin β) m l := by
        have b := (F.bundle_kernel_inf_truncation fin (l.trans width.ge)).1
        simp only [← Hom.map_inf, Ext.bdl_iff, Ext.ht_eq, b, true_and, ← width]
        exact F.ht_K_T fin m (l.trans width.ge)
      inf_eq p q m l := by rw [← Hom.map_inf, ← Hom.map_inf, T.value_inf F diag p q m (l.trans width.ge), Lax.map_bot]
      vanishes b x q co m w := by rw [← e.map_inf, ← e.map_inf, excessLength_ext, T.vanishes F diag copy b x q co m]
      excessLength_T x b β w := by simp only [← Hom.map_inf, excessLength_ext, T.excessLength_divisor diag x, Emb.excess_hom_eq] }
  have term {ψ} (b : IsBump ψ) := (T.divisor_spec Λ b).1
  refine ⟨⟨c.square.energy, arith.moderate lie, fun ψ => e.div (T.divisor Λ ψ), fun a b => ?_, fun a p => ?_, fun a b => ?_,
    fun b => (e.divisorDegree_div _).trans (T.divisor_spec Λ b).2.2, fun {k k'} p p' => ?_⟩, fun _ => rfl⟩
  · refine (congrArg _ (Λ.div_ext fun n => ?_)).trans (map_add ..)
    rw [map_add, term a, term b, term (bump_add a b)]; exact T.add (a.shift _) (b.shift _)
  · refine (congrArg _ (Λ.div_ext fun n => ?_)).trans (map_smul ..)
    rw [map_smul, term a, term (a.smul p)]; exact T.smul _ (a.shift _)
  · refine (congrArg _ (Λ.div_ext fun n => ?_)).trans (e.div_sup ..)
    rw [Λ.term_sup, term a, term b, term (bump_sup a b)]; exact T.sup (a.shift _) (b.shift _)
  let F := c.factor k
  obtain ⟨g, d⟩ := Site.exists_disjoint (c.factor k').countable F.countable
  let G := (c.factor k').copy g
  have copy := (c.factor k').copy_spec g
  have width : G.width = k' := copy.width.trans (c.width_factor p')
  replace d : Disjoint F.sites G.sites := d
  refine ⟨frame (g := 1) (c.width_factor p) fun _ => (perm_one _).symm, frame width copy.K, d, fun {Ψ w} (fin : c.square.Fin Ψ) m l =>
    ⟨e (δ (T.ext (G.Γ (F.K Ψ ⊓ F.T w)))), by simpa using G.neutral_Γ _, ?_, fun {φ α} x y co u => ?_⟩⟩
  · have b := (F.bundle_kernel_inf_truncation fin (c.width_factor p ▸ l)).1
    have := le_rk_sections G (B := F.K Ψ ⊓ F.T w) (by member) b
    simp only [F] at b
    simpa only [frame, ← Hom.map_inf, Ext.bdl_iff, Ext.ht_eq, b, Emb.rk_eq, width] using this
  simp only [frame, ← e.map_inf, ← e.map_sup, Emb.le_iff]
  refine (diag _).le ((T.to_K Λ G (y.shift u)).sup ((T.to_K Λ F (x.shift u)).inf (diag _))) fun n => ?_
  simp only [← Hom.map_inf, ← Hom.map_sup, Emb.le_iff, Flow.shift_shift]
  exact sections_le_shift arith.zeros.binomial d co fin.1 x y w _

theorem exists_low [Integers.Large L] {Θ : Integers.Theta L} {F₀ F : SubField L} (M : Cover Θ Z) (lie : Z.Lie) (primes : DefinesPrimes Θ F₀)
    (steps : StepsIn F₀ F) :
    ∃ (L₁ : Lin) (_ : World L₁) (_ : Integers.Large L₁) (φ : Ext L L₁) (M₁ : Cover (Θ.map φ.weak) Z) (S : Low M₁) (O : LimitSubfieldData F₀ F φ),
      φ.KeepsSlopes ∧ Enlarges M φ M₁ ∧ ∀ ψ, IsBump ψ → (∀ u z, ψ (u * z) = ψ (z * u)) → S.J ψ ∈ O.div := by
  obtain ⟨C, _, _, _, ⟨R⟩⟩ := CoversAreCurves.out M
  have arith := Motives.GaloisCurveConstruction.arithmetic R
  have := Crossings.arith arith
  obtain ⟨D, _, ⟨T⟩⟩ := exists_twists R.curve lie
  obtain ⟨D', _, ⟨Λ⟩⟩ := HasLimits.out (hyperfilter ℕ) (fun _ => D) (fun _ => 1) Nat.hyperfilter_le_atTop fun _ => one_pos
  obtain ⟨δ, k, -, diag⟩ := Λ.exists_ext
  let χ := T.ext.comp R.ext
  obtain ⟨L₁, _, e, k', _⟩ := GaussianFoundations.Large.exists_large ((δ.comp χ).weak.primes Θ.primes) (Λ.hasSwaps_neutral fun _ => T.swaps R.swaps)
  have keeps := (k'.comp (k.comp (T.keeps.comp R.keeps))).slopes
  obtain ⟨M₁, big⟩ := exists_enlarges M keeps
  obtain ⟨O, old⟩ := exists_limit_extension_div_mem steps χ (T.keeps.comp R.keeps).slopes Λ δ diag e k'.slopes
  let j := e.comp (δ.comp T.ext)
  have act u {X : C.Sub Unit} (a : R.curve.Alg X) : M₁.field (j X) ∧ M₁.act u (j X) = j (R.curve.tr u X) := by
    let P := agree ((M₁.act u).comp (j.toFieldEmbedding.toPartialFieldEmb (M₁.field.preimage j.toFieldEmbedding)) fun _ _ _ => id)
      (j.toFieldEmbedding.compPartialFieldEmb (F := R.field) ⟨R.curve.tr u, fun _ _ _ => R.curve.tr_perm ..⟩)
    suffices P X from ⟨this.1.1, this.2⟩
    refine R.curve.alg_le P.closed (fun _ _ X h => ?_) (fun g z => P.perm_mem g ?_) a
    · have n := j.neutral_iff.2 (R.curve.C.neutral h)
      exact ⟨⟨M₁.act.constants_le n, R.curve.alg_of_const h⟩, (M₁.act.const u n).trans (congrArg (j ·) (R.curve.tr_const h).symm)⟩
    obtain ⟨A, a, code⟩ := R.code
    have m := M.act.mem z a
    rw [code]
    exact ⟨⟨big.field_eq.ge (le_sup_right (a := constants L₁) ⟨_, m, rfl⟩), R.alg m⟩, (big.act u m).trans (congrArg (j ·) (R.tr_ext m u).symm)⟩
  obtain ⟨S, eq⟩ := T.exists_low diag arith lie e M₁ act
  refine ⟨L₁, ‹_›, ‹_›, _, M₁, S, O, keeps, big, fun ψ b central => ?_⟩
  obtain ⟨term, p, -⟩ := T.divisor_spec Λ b
  refine eq ψ ▸ old _ p (.of_forall fun n => term n ▸ (T.central (b.shift _) (fun u z => ?_) (primes R)).mono ?_)
  · simp only [Flow.shift, lowPointTranslation, inv_inv, mul_assoc]
    rw [central, mul_assoc, Z.real_comm]
  · rintro _ _ _ ⟨_, ⟨X, m, rfl⟩, rfl⟩; exact ⟨X, m, rfl⟩

end LanglandsGroupTheory
