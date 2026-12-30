import Gln.GaussianModel.SteinbergForms.Deformation.Sections.Main
import Gln.GaussianModel.SteinbergForms.Definite.WangSpecialCase.Deformation.Defs
import Gln.GaussianModel.SteinbergForms.Definite.WangSpecialCase.Deformation.Sections

noncomputable section

namespace SteinbergForms.Deform
open Abelian Sections SteinbergRankThree.Half Theta CM Topology NumberField
open Filter hiding Germ
open GaussianFoundations (Lin Tensor)
open Maass (Scale)
open Fintype (card)
open Definite.Wang (HasTurns)
open scoped Classical

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [RankTwoForms.ValuedField K] [SteinbergRankThree.AdicField σ K] {α : Type} [Fintype α]

namespace Sections
variable {site : α → D} {g g' t u : (Full D)ˣ}

theorem modulus_eq_one_of_reducedNorm_eq_algebraMap {a : F} (e : reducedNorm₂ g.1 = algebraMap F FullAdeleRing a) : modulus g = 1 := by
  refine (pow_eq_one_iff_of_nonneg (modulus_pos g).le n_ne_zero).1 ?_
  have z : a ≠ 0 := by rintro rfl; exact ((unitReducedNorm g).isUnit.map (Away.fin (lam 0) (Finset.notMem_empty _))).ne_zero (by simp [e])
  rw [← map_pow, ← Full.modulus_unitOf (Units.mk0 (algebraMap F D a) (by simpa))]
  simp only [modulus, MonoidHom.comp_apply]; congr 2; ext1
  rw [val_unitNrd, val_unitNrd, val_unitAddr, reducedNorm_of₂, Units.val_mk0, baseReducedNorm_algebraMap, Units.val_pow_eq_pow_val, map_pow, e, map_pow]

theorem mem_ellUnits {a : F} (m : g ∈ CM.units) (e : reducedNorm₂ g.1 = algebraMap F FullAdeleRing a) {d} {g' : G} (h : unitAddr d * g'.1 = Full.toAddr g) : d ∈ ellUnits := fun v l => by
  obtain rfl : baseReducedNorm d.1 = a := (algebraMap F Scal).injective (by simpa [Full.toAddr, e] using congr(reducedNorm₂ $(h).1))
  simpa [e, absReducedNorm_apply, Inert.abv_apply] using m v (mem_primesOverEll.2 l)

theorem IsTwist.turns [Nonempty α] {c} {S : Setup c} (tw : IsTwist S t) (a : g ∈ CM.units ⊓ fits {c}) (b : g' ∈ CM.units ⊓ fits {c}) (m : modulus g' = modulus g)
    (e : t * u * t⁻¹ = g' * 1 * g⁻¹) : ((member a site).series S).Turns S.q S.Lifts' ((member b site).series S) (Full.toAddr u) := by
  have e' : t * u⁻¹ * t⁻¹ = g * 1 * g'⁻¹ := by simpa [mul_assoc] using congr($e⁻¹)
  exact Member.turns S (by rw [vol_member, vol_member, m]) (close_member a b (fixes_one site) (e ▸ (tw u.1).1) (e ▸ (tw u.1).2))
    (close_member b a (fixes_one site) (e' ▸ (tw u⁻¹.1).1) (e' ▸ (tw u⁻¹.1).2))

theorem IsTwist.hasTurns {S : Setup column} (tw : IsTwist S t) (mem : t ∈ CM.units ⊓ fits {column}) (one : modulus t = 1)
    (E : Tubes (blockOf column) S.q (S.φ.map S.toCl) (S.X.log.map S.e) S.Lifts) (ad : E.Admits S.Lifts') : HasTurns K S.e E.special t := by
  rintro α _ site ⟨j, l⟩ R R0
  have triv (h B) {r : Width} {w} {ν : α → ℝ} (pos : r.Pos) (o : 0 < w) (n : ∀ a, ν a ≤ 0) : ∃ X : Deformation (Option α) K 6 B r,
      (∀ g u : G, G.toGc u ∈ realFactor.rotations → X.fibre (g * u) = X.fibre g) ∧
      ∀ g ∈ CM.units, g ∈ fits {column} → (∃ a : F, reducedNorm₂ g.1 = algebraMap F FullAdeleRing a) → ∀ (d : D'ˣ) (g' : G), unitAddr d * g'.1 = Full.toAddr g →
        (X.fibre g' (unitMat d)⁻¹ E.special).Computes ((Model.special K S.e (t * g) h r w).comap fun a => (site a, ν a)) :=
    (exists_trivial 6 B pos).imp fun X k => ⟨fun _ _ _ => k.1 .., fun _ _ _ _ _ _ _ => k.2 _ _ _ _ fun a => ker_special _ _ _ _ o (n a) _⟩
  obtain e | _ := isEmpty_or_nonempty α
  · exact ⟨1, fun h _ _ => ⟨⟨1, fun _ => .univ, 1, le_rfl, by simp, one_pos⟩, le_rfl, fun w m _ _ _ pos _ => triv _ _ pos ((inv_pos.2 R0).trans_le m.1) e.elim⟩⟩
  have v : 0 < (polarised {column} 1 1).size := by simpa [vol_member, one] using (member mem site).vol_pos
  obtain ⟨H, h₁, h₂⟩ := ((eventually_ge_atTop R).and ((tendsto_id.atTop_mul_const v).eventually_ge_atTop (max 1 (R ^ card Ix)))).exists
  obtain ⟨c, χ, B, bc, int, ⟨A, block, log⟩, ex⟩ := E.exists_equivariant α ad (by rw [Germ.jacobian_map]; exact IsUnit.map S.e.mapMatrix (by convert S.X.isUnit_jacobian)) 6 H
  refine ⟨c, fun h p m => ?_⟩
  have hm : h ∈ CM.units ⊓ fits {column} := ⟨p.1, .inr fun w => (p.2 w).elim fun _ e => e ▸ Matrix.isDiag_diagonal _⟩
  let x := member (mul_mem mem hm) site
  refine ⟨B _ (x.rules S), (bc ..).le, fun w wm ν nu r pos _ => ?_⟩
  have o := (inv_pos.2 R0).trans_le wm.1
  obtain n | n := forall_or_exists_not fun a => ν a ≤ 0
  · exact triv _ _ pos o n
  simp only [not_le] at n
  have sp := stretch_pos pos
  have le {a} (l : a ≤ max 1 (R ^ card Ix)) : (w * stretch r) ^ card Ix * a ≤ H * ((w * stretch r) ^ card Ix * (polarised {column} 1 1).size) := by
    grw [l, h₂, mul_left_comm]; rfl
  obtain ⟨X, takes, turns, near⟩ := ex K ⟨r, ν, w * stretch r, _, pos, n, by positivity, by positivity, fun a => (le_of_abs_le (nu a)).trans h₁,
    (mul_one _).ge.trans (le (le_max_left ..)), le_trans (by
      rw [← stretch_pow pos, ← mul_pow]; gcongr; grw [← wm.1]; exact le_of_eq (by field_simp)) (le (le_max_right ..))⟩
  refine ⟨X _ (x.rules S), fun g u k => ?_, fun g unit f ⟨a, norm⟩ d g' eq => ?_⟩
  · obtain ⟨u, rfl⟩ := Full.toG_surjective u
    refine takes _ _ _ _ _ (tw.takes _ _ rfl (by group) (fixes_conj l p k) ?_) g
    simpa [mul_assoc] using fixes_conj l p (k := u⁻¹) (by rw [map_inv]; exact inv_mem k)
  have gm := mul_mem (mul_mem mem (show g ∈ CM.units ⊓ fits {column} from ⟨unit, f⟩)) hm
  have m' : modulus (t * g * h) = 1 := by simp [one, m, modulus_eq_one_of_reducedNorm_eq_algebraMap norm]
  replace turns := turns _ (x.rules S) _ ((member gm site).rules S) _ (tw.turns (u := g) _ gm (by rw [m']; simp [one, m]) (by group)) ⟨d, mem_ellUnits unit norm eq⟩ g' 1
    (eq.trans (one_mul _).symm) (unitMat d)⁻¹ _ (region_mono zero_le E.special_mem)
  rw [mul_inv_cancel] at turns
  obtain ⟨q, k⟩ := ((member gm site).series S).exists_isPlain (σ := σ) int (w := weights (blockOf column) r) (fun _ => inv_pos.2 (pos _)) n (w * stretch r)
    (u := (w * stretch r) ^ card Ix * (polarised {column} 1 1).size) (by positivity)
  have := k.free
  have := (X _ (x.rules S)).free g' (unitMat d)⁻¹ E.special
  refine .near ?_ fun θ t => ((near _ _ q k θ t).trans (turns θ t).symm).mono (by simp)
  simpa only [Model.special, Model.label, one_mul, Model.dilate_comm, mul_assoc] using
    computes_member (K := K) S gm m' (fun a => ⟨_, coprime_addrLevel.pow_left j, l a⟩) pos o int block log k

end Sections

theorem _root_.SteinbergForms.Definite.Wang.exists_hasTurns (num : Qbar →+* Cl) (h : ∀ a, num (baseFieldEmbedding₂ a) = algebraMap ℚ_[ℓ] _ (embL 0 a)) :
    ∃ z ∈ region Hs₂ 0, (∀ (γ : D'ˣ) (x : M), γ.1 = ofM x → unitMat γ • z = z) ∧ ∃ u : GaussianFoundations.Ideles.Idele M,
      CM.Special.std.idele u ∈ CM.units ∧ modulus (CM.Special.std.idele u) = 1 ∧
      ∀ {σ : Scale} (K : Lin) [Tensor K] [RankTwoForms.ValuedField K] [SteinbergRankThree.AdicField σ K], HasTurns K num z (CM.Special.std.idele u) := by
  obtain ⟨S, rfl⟩ := exists_setup (c := column) num h
  obtain ⟨E, ad⟩ := S.exists_admits
  obtain ⟨t, m, c, tw⟩ := exists_isTwist S
  obtain ⟨u, rfl⟩ := Legs.Heights.exists_ideleM c
  obtain ⟨v, s, e, one⟩ : ∃ v s, CM.Special.std.idele v = dilate s * CM.Special.std.idele u ∧ modulus (dilate s * CM.Special.std.idele u) = 1 :=
    ⟨GaussianFoundations.Ideles.realIdele M (Real.log (modulus (CM.Special.std.idele u))) * u, _, by rw [map_mul, CM.Special.idele_real], by
      rw [map_mul, Model.modulus_dilate, Real.exp_neg, Real.exp_log (modulus_pos _), inv_mul_cancel₀ (modulus_pos _).ne']⟩
  have unit := e ▸ mul_mem (Model.dilate_mem s) m
  refine ⟨E.special, E.special_mem, E.smul_special, v, unit, e ▸ one, fun K _ _ _ =>
    IsTwist.hasTurns (fun x => ?_) ⟨unit, CM.Special.idele_mem_fits ..⟩ (e ▸ one) E ad⟩
  rw [e, Model.dilate_comm, mul_inv_rev, Units.val_mul, Units.val_mul, mul_assoc _ _ x, show (dilate s).1 * x = x * dilate s from Algebra.commutes ..]
  simpa only [mul_assoc, Units.mul_inv_cancel_left] using tw x

end SteinbergForms.Deform
