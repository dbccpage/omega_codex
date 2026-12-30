import Gln.GaussianModel.SteinbergForms.Deformation.Sections.TrivialDeformation
import Gln.GaussianModel.SteinbergForms.Deformation.Sections.MixedCMPoints
import Gln.GaussianModel.SteinbergForms.Deformation.Shells.Main
import Gln.GaussianModel.SteinbergForms.Deformation.Tubes.Main
import Gln.GaussianModel.SteinbergForms.Legs.Heights.Points.SharpHeight
import Gln.GaussianModel.SteinbergForms.Model.FixingAdeles
import Gln.GaussianModel.SteinbergForms.Model.MixedCMPoints

noncomputable section
namespace SteinbergForms.Deform
open Abelian Sections SteinbergRankThree.Half Theta CM Topology NumberField
open Filter hiding Germ
open GaussianFoundations (Lin Tensor)
open Maass (Scale)
open Fintype (card)
open scoped Classical

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [RankTwoForms.ValuedField K] [SteinbergRankThree.AdicField σ K] {α : Type} [Fintype α]

namespace Sections
variable {site : α → D} {g g' h t k : (Full D)ˣ}

omit [Fintype α] in
theorem fixes_conj {j} (l : ∀ a, addrLevel ^ j • site a ∈ lattice 1) (p : Model.Plain h) {k : NormOneGroup D FullAdeleRing} (m : Full.toGc k ∈ realFactor.rotations) :
    Fixes site (h⁻¹ * k.1 * h) := by
  obtain ⟨_, u, e⟩ := m
  obtain ⟨g, su, rfl⟩ := mem_realFactor_U.1 u
  obtain ⟨k, rfl⟩ := mul_left_surjective (NormOneGroup.real D ∅ g) k
  replace e : Full.toGc k = 1 := by rw [map_mul] at e; exact left_eq_mul.1 ((incl_ofD g).symm.trans e)
  obtain ⟨-, s, one⟩ := G.mem_unseen.1 (G.toGc_eq_one.1 e)
  have conj {R : Type} [Ring R] (f : Full D →+* R) {x : (Full D)ˣ} (c : Commute (f x) (f h)) : f (h⁻¹ * x * h).1 = f x := by
    rw [Units.val_mul, Units.val_mul, mul_assoc, map_mul, map_mul, c.eq, ← map_mul, ← map_mul, h.inv_mul_cancel_left]
  have unit := mul_mem (mul_mem (inv_mem p.1) (Model.mem_units (NormOneGroup.real D ∅ g * k))) p.1
  have fin (v n) (m : v ∉ primesOverEll) : ∃ r : v.adicCompletion F, Addr.fin v n (h⁻¹ * (NormOneGroup.real D ∅ g * k).1 * h).1 = algebraMap _ _ r ∧ ‖r‖ = 1 ∧
      ((addrLevel : 𝓞 F) ∈ v.asIdeal → r = 1) := by
    rw [mem_primesOverEll] at m
    obtain ⟨r, f⟩ := s v (notMem_excludedPlaces m) m
    have : Addr.fin v n (NormOneGroup.real D ∅ g * k).1.1 = algebraMap _ _ r := by simpa using (Full.fin_addr_eq_iff _).1 f
    exact ⟨r, (conj _ (this ▸ Algebra.commutes ..)).trans this, (pow_eq_one_iff_of_nonneg (norm_nonneg r) n_ne_zero).1 (by simpa using congr(‖reducedNorm₂ $f.symm‖)),
      fun q => (algebraMap _ (Alg D' (v.adicCompletion F))).injective (by rw [← f, one v _ q, map_one])⟩
  have keep (v n x) (i : x ∈ integersAt v) : x * Addr.fin v n (h⁻¹ * (NormOneGroup.real D ∅ g * k).1 * h).1 ∈ integersAt v := by
    by_cases m : v ∈ primesOverEll
    · exact (mul_mem_integersAt unit m).2 i
    obtain ⟨r, e, o, -⟩ := fin v n m
    rwa [e, ← Algebra.commutes, ← Algebra.smul_def, smul_mem_integersAt o]
  refine ⟨fun w => ?_, fun x i => mem_integers_iff.2 fun v n => map_mul (Addr.fin v n) x _ ▸ keep v n _ (mem_integers_iff.1 i v n),
    fun a => mem_integers_iff.2 fun v n => ?_⟩
  · obtain ⟨r, one, s⟩ := Matrix.SpecialLinearGroup.mem_center_iff.1 (ArchimedeanGroup.ofD_eq_one.1 ((proj_toG k).symm.trans (by simp [e])) w)
    obtain ⟨c, z⟩ := p.2 w
    rw [show realMat _ w = _ from conj (realSplit D ∅ w).mat (show Commute _ (realMat h.1 w) from z ▸ (Algebra.commutes ..).symm), Subgroup.coe_mul, Units.val_mul, map_mul]
    refine mul_mem (Eq.subst (motive := (· ∈ Matrix.unitaryGroup (Fin n) ℂ)) congr(($(G.realPart_real (B := D) (S := ∅) g) w).1).symm (Cartan.mem_specialUnitary.1 (su w)))
      (Eq.subst (motive := (· ∈ Matrix.unitaryGroup (Fin n) ℂ)) s ?_)
    simp [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, Complex.conj_mul', Complex.norm_eq_one_of_pow_eq_one one Fintype.card_ne_zero]
  rw [map_sub, map_mul]
  by_cases d : (addrLevel : 𝓞 F) ∈ v.asIdeal
  · obtain ⟨r, e, -, o⟩ := fin v n fun m => notMem_of_coprime coprime_addrLevel m d
    rw [e, o d]; simp
  have := mem_integers_iff.1 (mem_lattice.1 (l a)) v n
  rw [Units.val_one, mul_one, map_nsmul, map_nsmul, nsmul_mem_integersAt fun q => d (v.isPrime.mem_of_pow_mem j (by simpa using q))] at this
  exact sub_mem (keep v n _ this) this

theorem IsTwist.takes [Nonempty α] {c} {S : Setup c} (tw : IsTwist S t) (a : g ∈ CM.units ⊓ fits {c}) (b : g' ∈ CM.units ⊓ fits {c}) (m : modulus g' = modulus g)
    {u : NormOneGroup D FullAdeleRing} (e : t * u.1 * t⁻¹ = g' * k * g⁻¹) (f : Fixes site k) (f' : Fixes site k⁻¹) :
    ((member a site).series S).Takes S.q S.Lifts ((member b site).series S) (Full.toG u) := by
  have e' : t * u⁻¹.1 * t⁻¹ = g * k⁻¹ * g'⁻¹ := by simpa [mul_assoc] using congr($e⁻¹)
  exact Member.takes S (by rw [vol_member, vol_member, m]) (close_member a b f (e ▸ (tw u.1.1).1) (e ▸ (tw u.1.1).2))
    (close_member b a f' (e' ▸ (tw u⁻¹.1.1).1) (e' ▸ (tw u⁻¹.1.1).2))

variable {r : Width}

def stretch (r : Width) : ℝ := r 0 * Real.exp ((Real.log (r 1) - Real.log (r 0)) / n / Module.finrank ℚ F) ^ 2

theorem stretch_pos (p : r.Pos) : 0 < stretch r := mul_pos (p 0) (by positivity)

theorem weight_label (p : r.Pos) (m : modulus g = 1) :
    ((polarised {column} (Model.label g r).1 1).scale (Model.label g r).2).weight = weights (blockOf column) r := by
  ext k
  by_cases a : k.1 = column <;> by_cases b : k.1.1 = CM.place <;>
    simp [Model.label, weights, blockOf, a, b, m, Model.modulus_dilate, Real.exp_sub, Real.exp_log (p _), div_right_comm (r 0) (r 1), (p 0).ne']

theorem stretch_pow (p : r.Pos) : stretch r ^ card Ix = ∏ i, r ((blockOf column i).getD 0) := by
  have := congr((∏ i, $(weight_label (g := 1) p (by simp)) i)⁻¹)
  simp only [weights, Finset.prod_inv_distrib, inv_inv, Polarised.scale_weight, Finset.prod_div_distrib, prod_weight] at this
  rw [← this, stretch, Model.label, mul_one, Model.modulus_dilate, Real.exp_log (p 0), Finset.prod_const, inv_div, div_inv_eq_mul, mul_pow, ← pow_mul,
    ← Real.exp_nat_mul, ← Real.exp_nat_mul, Fintype.card_prod (α := Col), ← mul_assoc, ← finrank_rat_M, ← Module.finrank_mul_finrank ℚ F M, finrank_M]
  have := Module.finrank_pos (R := ℚ) (M := F)
  congr 2
  · simp
  · simp only [Nat.cast_mul, Fintype.card_fin]; field_simp

theorem computes_member [Nonempty α] (S : Setup column) (a : g ∈ CM.units ⊓ fits {column}) (m : modulus g = 1) (l : ∀ a, PrimeTo ℓ (site a)) (pos : r.Pos) {w}
    (o : 0 < w) {χ : Germ Ix Ix Cl} (int : χ.IsInt) {A : GL Ix Cl} (block : ∀ b c, blockOf column b ≠ blockOf column c → A.1 b c = 0)
    (log : ((Germ.ofMatrix A.1).comp (S.X.log.map S.e)).comp χ = .id) {p : Fibre σ (Option α)} {ν}
    (h : ((member a site).series S).IsPlain p χ (weights (blockOf column) r) ν (w * stretch r) ((w * stretch r) ^ card Ix * (polarised {column} 1 1).size)) :
    p.Computes ((Model.special K S.e 1 g r w).comap fun a => (site a, ν a)) := by
  have e (x y : Full D) : x * (Model.label g r).1.1 - y ∈ integers ↔ x * g.1 - y ∈ integers :=
    mem_integers_congr fun v n => by rw [map_sub, map_sub, Model.label, Legs.Heights.fin_mul_dilate]
  rw [Model.special, one_mul]
  refine (member a site).computes S (y := (polarised {column} (Model.label g r).1 1).scale (Model.label g r).2) (t := w * stretch r)
    (s := fun a => torsion _ (site a)) (A := A⁻¹) (Submodule.ext fun d => by simpa [mem_lattice] using e (Alg.of FullAdeleRing d) 0) (mul_pos o (stretch_pos pos)) o ?_
    (by simp) (fun i => ?_) int ?_ (fun j k n => ?_) (by rwa [weight_label pos m, vol_member, m, one_pow, one_mul])
  · have k (r : ℝ) (m : Mats) : mulMat {column} 1 (r • m) = r • mulMat {column} 1 m := by ext; simp [mulMat, mulMatOf, mul_left_comm]
    have d (t : ℝ) : dilate t ∈ fits {column} := neg_neg t ▸ CM.Special.std.idele_real (-t) ▸ CM.Special.idele_mem_fits ..
    rw [pol_member, Polarised.scale_pol, Model.label, pol_of_fits (mul_mem (d _) a.2), Units.val_mul, map_mul, Legs.Heights.realMat_dilate, smul_one_mul, polar, polar, k,
      Matrix.conjTranspose_smul, star_trivial, smul_mul_assoc, smul_mul_smul_comm, Real.exp_log (pos 0), stretch]
    module
  · rw [member_site, toTame_eq (Λ := (member a site).Λ) (Tame.mem_iff.2 ((l i).imp fun _ h => ⟨h.1, smul_torsion_mem.2 h.2⟩))]
    exact (Submodule.Quotient.eq _).2 (sub_torsion_mem.2 ((e _ _).1 (torsion_spec ..)))
  · simpa [← Germ.comp_assoc, Germ.ofMatrix_comp] using congr((Germ.ofMatrix A⁻¹.1).comp $log)
  have : Commute A.1 (.diagonal fun i => if blockOf column i = blockOf column k then 1 else 0) :=
    Matrix.ext fun x y => by by_cases e : blockOf column x = blockOf column y <;> simp [e, block]
  simpa [show blockOf column j ≠ blockOf column k from fun e => n (by rw [weight_label pos m, weights, e]; rfl), -Matrix.coe_units_inv]
    using congr($this.units_inv_left.eq j k)

theorem ker_special (num g h r) {w ν} (o : 0 < w) (l : ν ≤ 0) (a) : (Model.special K num g h r w).ker (a, ν) = ⊤ := by
  obtain ⟨b, R, f, e⟩ := ((polarised {column} (g * (Model.label h r).1) 1).scale (Model.label h r).2).exists_adic_eq K num o
  refine congr($(e).ker _).trans (top_unique (le_trans ?_ (Controls.rowKer_le (P := fun i => (0 : Matrix (Fin (b.dim i)) _ Cl)) (.of_rows (.of_forall fun i d => .inl ?_)))))
  · rw [f.rowKer_square IsInt.zero.ordinary, ← SteinbergRankThree.val_ordOp, SteinbergRankThree.ordOp_zero]; intro; simp
  · exact funext fun _ => ite_eq_right ((mul_nonpos_of_nonpos_of_nonneg l (by simp)).trans (Theta.weight_nonneg (Polarised.weight_pos _) d)).not_gt

theorem IsTwist.hasDeformations {S : Setup column} (tw : IsTwist S t) (mem : t ∈ CM.units ⊓ fits {column}) (one : modulus t = 1)
    (E : Tubes (blockOf column) S.q (S.φ.map S.toCl) (S.X.log.map S.e) S.Lifts) : HasDeformations K S.e E.special t := by
  rintro α _ site ⟨j, l⟩ R R0
  have triv (h B) {r : Width} {w} {ν : α → ℝ} (pos : r.Pos) (o : 0 < w) (n : ∀ a, ν a ≤ 0) : ∃ X : Deformation (Option α) K 6 B r,
      (∀ g u : G, G.toGc u ∈ realFactor.rotations → X.fibre (g * u) = X.fibre g) ∧ ∀ g : NormOneGroup D FullAdeleRing, g.1 ∈ fits {column} →
        (X.fibre (Full.toG g) 1 E.special).Computes ((Model.special K S.e (t * g.1) h r w).comap fun a => (site a, ν a)) :=
    (exists_trivial 6 B pos).imp fun X k => ⟨fun _ _ _ => k.1 .., fun _ _ => k.2 _ _ _ _ fun a => ker_special _ _ _ _ o (n a) _⟩
  obtain e | _ := isEmpty_or_nonempty α
  · exact ⟨1, fun h _ _ => ⟨⟨1, fun _ => .univ, 1, le_rfl, by simp, one_pos⟩, le_rfl, fun w m _ _ _ pos _ => triv _ _ pos ((inv_pos.2 R0).trans_le m.1) e.elim⟩⟩
  have v : 0 < (polarised {column} 1 1).size := by simpa [vol_member, one] using (member mem site).vol_pos
  obtain ⟨H, h₁, h₂⟩ := ((eventually_ge_atTop R).and ((tendsto_id.atTop_mul_const v).eventually_ge_atTop (max 1 (R ^ card Ix)))).exists
  obtain ⟨c, χ, B, bc, int, ⟨A, block, log⟩, ex⟩ := E.exists_deformation α (by rw [Germ.jacobian_map]; exact IsUnit.map S.e.mapMatrix (by convert S.X.isUnit_jacobian)) 6 H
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
  obtain ⟨X, takes, near⟩ := ex K ⟨r, ν, w * stretch r, _, pos, n, by positivity, by positivity, fun a => (le_of_abs_le (nu a)).trans h₁,
    (mul_one _).ge.trans (le (le_max_left ..)), le_trans (by
      rw [← stretch_pow pos, ← mul_pow]; gcongr; grw [← wm.1]; exact le_of_eq (by field_simp)) (le (le_max_right ..))⟩
  refine ⟨X _ (x.rules S), fun g u k => ?_, fun g f => ?_⟩
  · obtain ⟨u, rfl⟩ := Full.toG_surjective u
    refine takes _ _ _ _ _ (tw.takes _ _ rfl (by group) (fixes_conj l p k) ?_) g
    simpa [mul_assoc] using fixes_conj l p (k := u⁻¹) (by rw [map_inv]; exact inv_mem k)
  have gm := mul_mem (mul_mem mem (show g.1 ∈ CM.units ⊓ fits {column} from ⟨Model.mem_units g, f⟩)) hm
  have m' : modulus (t * g.1 * h) = 1 := by simp [one, m]
  rw [← one_mul (Full.toG g), takes _ _ _ ((member gm site).rules S) _
    (tw.takes _ gm (by simp [one, m]) (by group) (fixes_one site) (by simpa using fixes_one site))]
  obtain ⟨q, k⟩ := ((member gm site).series S).exists_isPlain (σ := σ) int (w := weights (blockOf column) r) (fun _ => inv_pos.2 (pos _)) n (w * stretch r)
    (u := (w * stretch r) ^ card Ix * (polarised {column} 1 1).size) (by positivity)
  have := k.free
  have := (X _ ((member gm site).rules S)).free 1 1 E.special
  refine .near ?_ (near _ _ q k)
  simpa only [Model.special, Model.label, one_mul, Model.dilate_comm, mul_assoc] using
    computes_member (K := K) S gm m' (fun a => ⟨_, coprime_addrLevel.pow_left j, l a⟩) pos o int block log k

end Sections

theorem exists_hasDeformations (num : Qbar →+* Cl) (h : ∀ a, num (baseFieldEmbedding₂ a) = algebraMap ℚ_[ℓ] _ (embL 0 a)) :
    ∃ z ∈ region Hs₂ 0, (∀ (γ : D'ˣ) (x : M), γ.1 = ofM x → unitMat γ • z = z) ∧ ∃ u : GaussianFoundations.Ideles.Idele M,
      CM.Special.std.idele u ∈ CM.units ∧ modulus (CM.Special.std.idele u) = 1 ∧
      ∀ {σ : Scale} (K : Lin) [Tensor K] [RankTwoForms.ValuedField K] [SteinbergRankThree.AdicField σ K], HasDeformations K num z (CM.Special.std.idele u) := by
  obtain ⟨S, rfl⟩ := exists_setup (c := column) num h
  obtain ⟨E⟩ := S.nonempty_tubes
  obtain ⟨t, m, c, tw⟩ := exists_isTwist S
  obtain ⟨u, rfl⟩ := Legs.Heights.exists_ideleM c
  obtain ⟨v, s, e, one⟩ : ∃ v s, CM.Special.std.idele v = dilate s * CM.Special.std.idele u ∧ modulus (dilate s * CM.Special.std.idele u) = 1 :=
    ⟨GaussianFoundations.Ideles.realIdele M (Real.log (modulus (CM.Special.std.idele u))) * u, _, by rw [map_mul, CM.Special.idele_real], by
      rw [map_mul, Model.modulus_dilate, Real.exp_neg, Real.exp_log (modulus_pos _), inv_mul_cancel₀ (modulus_pos _).ne']⟩
  have unit := e ▸ mul_mem (Model.dilate_mem s) m
  refine ⟨E.special, E.special_mem, E.smul_special, v, unit, e ▸ one, fun K _ _ _ =>
    IsTwist.hasDeformations (fun x => ?_) ⟨unit, CM.Special.idele_mem_fits ..⟩ (e ▸ one) E⟩
  rw [e, Model.dilate_comm, mul_inv_rev, Units.val_mul, Units.val_mul, mul_assoc _ _ x, show (dilate s).1 * x = x * dilate s from Algebra.commutes ..]
  simpa only [mul_assoc, Units.mul_inv_cancel_left] using tw x

end SteinbergForms.Deform
