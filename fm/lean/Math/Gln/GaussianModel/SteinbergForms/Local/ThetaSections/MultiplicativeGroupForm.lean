import Gln.GaussianModel.SteinbergForms.Local.ThetaSections.TorsionPointMeans

noncomputable section
namespace SteinbergForms.Local.LocalThetaSections
open MvPowerSeries Abelian Filter Topology SteinbergForms.Leaf SteinbergForms.Leaf.Roots SteinbergRankThree.Half
open SteinbergRankThree.Datum (ℓ)
open scoped Matrix

section
variable {ι κ R : Type} [CommRing R]

variable (ι) in
def diag (g : Germ Unit Unit R) : Germ ι ι R := ⟨fun j => (Germ.proj fun _ => j).pull (g ()), by simp⟩
theorem diag_apply (g : Germ Unit Unit R) (j : ι) : diag ι g j = (Germ.proj fun _ => j).pull (g ()) := rfl
@[simp] theorem diag_id : diag ι (.id : Germ _ _ R) = .id := Germ.ext (by simp [diag_apply])
theorem diag_comp [Finite ι] (g h : Germ Unit Unit R) : (diag ι g).comp (diag ι h) = diag ι (g.comp h) := Germ.ext fun j => by
  simp only [Germ.comp_apply, diag_apply, ← Germ.comp_pull]; congr 2; exact Germ.ext (by simp [diag_apply])
theorem diag_within {S : Subring R} {g : Germ Unit Unit R} (h : g () ∈ within Unit S) (j) : diag ι g j ∈ within ι S := pull_within (fun _ => X_within j) h
end

variable [SteinbergRankThree.Datum] {ι κ : Type} [Fintype ι] [Fintype κ] {𝕜 : Coef}

def inC (𝕜 : Coef) : Subfield ℂ_[ℓ] := 𝕜.field.toSubfield.map (algebraMap Cl ℂ_[ℓ])
theorem inC_mono : Monotone inC := fun _ _ l _ ⟨x, m, e⟩ => ⟨x, l m, e⟩
theorem algebraMap_inC (c : ℚ_[ℓ]) : algebraMap _ _ c ∈ inC 𝕜 := ⟨_, 𝕜.algebraMap_mem c, (IsScalarTower.algebraMap_apply ..).symm⟩
theorem exists_int {c} (m : c ∈ inC 𝕜) (l : ‖c‖ ≤ 1) : ∃ z ∈ 𝕜.int, (z : ℂ_[ℓ]) = c := by
  obtain ⟨z, m, rfl⟩ := m; exact ⟨z, ⟨m, (PadicComplex.norm_extends ℓ z).ge.trans l⟩, rfl⟩

variable (ι 𝕜) in
abbrev rational := within ι (inC 𝕜).toSubring
theorem rational_mono {ι} : Monotone (rational ι) := fun _ _ l => within_mono (inC_mono l)

def logOne : Germ Unit Unit ℂ_[ℓ] := ⟨fun _ => PowerSeries.log _, fun _ => PowerSeries.constantCoeff_log⟩
abbrev linearGerm (B : Matrix κ ι ℚ_[ℓ]) : Germ ι κ ℂ_[ℓ] := .ofMatrix (B.map (algebraMap _ _))

theorem log_prod (a : ι → ℕ) : ∃ ψ : Germ ι Unit ℂ_[ℓ], ψ () = ∏ j, (X j + 1) ^ a j - 1 ∧ ψ.pull (logOne ()) = ∑ j, a j • diag ι logOne j := by
  classical
  have k (ψ : Germ ι Unit ℂ_[ℓ]) (i) : pderiv i (ψ.pull (logOne ())) * (ψ () + 1) = pderiv i (ψ () + 1) := by
    have : ψ.pull (pderiv () (logOne ()) * (1 + X ())) = ψ.pull 1 := congrArg _ PowerSeries.derivative_log_mul_one_add_X
    simp only [map_mul, map_add, map_one, Germ.pull_X] at this
    rw [Legs.Congr.pderiv_pull, Fintype.sum_unique, (pderiv i).map_add, pderiv_one]; linear_combination pderiv i (ψ ()) * this
  let ψ : Germ ι Unit ℂ_[ℓ] := ⟨fun _ => ∏ j, (X j + 1) ^ a j - 1, by simp⟩
  refine ⟨ψ, rfl, pderiv.ext (fun i => mul_right_cancel₀ (b := ψ () + 1) (fun e => by simpa using congr(constantCoeff $e)) ?_) (by simp)⟩
  let M : Submonoid (MvPowerSeries ι ℂ_[ℓ] × Multiplicative (MvPowerSeries ι ℂ_[ℓ])) := ⟨⟨{x | pderiv i x.2.toAdd * x.1 = pderiv i x.1}, fun {x y} a b => by
    simp only [Set.mem_ofPred_eq] at a b; simp [← a, ← b]; ring⟩, by simp⟩
  have := M.prod_mem (t := .univ) fun j _ => M.pow_mem (x := (X j + 1, .ofAdd (diag ι logOne j))) (k (.proj fun _ => j) i) (a j)
  rw [k, show ψ () + 1 = _ from sub_add_cancel ..]
  simpa [M, Prod.fst_prod, Prod.snd_prod, eq_comm] using this

open MvPowerSeries.WithPiTopology in
theorem exists_power {B : Matrix κ ι ℚ_[ℓ]} (h : ∀ i j, ‖B i j‖ ≤ 1) : ∃ ψ : Germ ι κ ℂ_[ℓ], (∀ i, ψ i ∈ integral ι) ∧
    (diag κ logOne).comp ψ = (linearGerm B).comp (diag ι logOne) ∧ ∀ x i, ev (ψ i) (coordAt 0 x) = coordAt 0 (lin B x) i := by
  have u : IsUnit (jacobian logOne) := by
    rw [show jacobian logOne = 1 from Matrix.ext fun _ _ => PowerSeries.coeff_one_log]; exact isUnit_one
  let L (a : ι → ℚ_[ℓ]) : Germ ι Unit ℂ_[ℓ] := ⟨fun _ => ∑ j, algebraMap _ ℂ_[ℓ] (a j) • diag ι logOne j, by simp⟩
  let E (a) := logOne.inv.comp (L a) ()
  have c (d) : Continuous fun a => coeff d (E a) := by
    simp only [E, Germ.comp_apply, Germ.coeff_pull, Germ.mono, Finsupp.prod, L, Germ.coe_mk]
    exact continuous_finsetSum _ fun e _ => continuous_const.mul ((continuous_coeff _ d).comp (by fun_prop))
  have nat (a : ι → ℕ) : E (a ·) = ∏ j, (X j + 1) ^ a j - 1 := by
    obtain ⟨ψ, e, f⟩ := log_prod a
    have : L (a ·) = logOne.comp ψ := Germ.ext fun _ => by simp [L, f, Nat.cast_smul_eq_nsmul]
    simp only [E, this, ← Germ.comp_assoc, Germ.inv_comp u, Germ.id_comp, e]
  have key (i) : E (B i) ∈ integral ι ∧ ∀ x, ev (E (B i)) (coordAt 0 x) = chr (B i) x - 1 := by
    obtain ⟨_, m, t⟩ := mem_closure_iff_seq_limit.1 (mem_closure_nat (h i))
    choose a e using m
    obtain rfl := funext e
    refine (tendsto_ev (G := fun n => E (a n ·)) (fun n => nat _ ▸ sub_mem (prod_mem fun j _ => pow_mem (add_mem (X_within j) (one_mem _)) _) (one_mem _))
      fun d => ((c d).tendsto _).comp t).imp_right fun s x => tendsto_nhds_unique (s _ (coordAt_lt 0 x)) ?_
    refine (((show Continuous fun a => chr a x - 1 by unfold chr; fun_prop).tendsto _).comp t).congr fun n => ?_
    have := ev_coe (∏ j, (.X j + 1) ^ a n j - 1) (coordAt 0 x)
    rw [← MvPolynomial.coeToMvPowerSeries.ringHom_apply, map_sub, map_prod] at this
    simpa [nat, chr, coordAt, ← apply_nat_mul] using this.symm
  refine ⟨⟨fun i => E (B i), by simp [E]⟩, fun i => (key i).1, Germ.ext fun i => ?_, fun x i => by simp [(key i).2, chr, coordAt, lin_apply]⟩
  refine .trans ?_ ((congr(($(Germ.comp_inv u)).comp (L (B i)) ())).trans (by rw [Germ.id_comp, Germ.ofMatrix_comp_apply]; rfl))
  rw [Germ.comp_assoc, Germ.comp_apply, diag_apply, ← Germ.comp_pull, Germ.comp_apply]; congr 2; exact Germ.ext (by simp [E])

structure Curve where
  (log exp η θ : Germ Unit Unit ℂ_[ℓ])
  log_exp : log.comp exp = .id
  exp_log : exp.comp log = .id
  η_θ : η.comp θ = .id
  θ_η : θ.comp η = .id
  η_int : η () ∈ integral Unit
  θ_int : θ () ∈ integral Unit
  period : ∃ Ω : ℂ_[ℓ], log.comp η () = Ω • logOne ()
  coef : Coef
  log_over : log () ∈ rational Unit coef
  exp_over : exp () ∈ rational Unit coef

namespace Curve
variable (E : Curve) {x : Pt ι} {f : Pt ι → ℂ_[ℓ]} {F : MvPowerSeries ι ℂ_[ℓ]} {t : ι → ℂ_[ℓ]}

def τ (x : Pt ι) (j : ι) : ℂ_[ℓ] := ev (diag ι E.η j) (coordAt 0 x)

theorem ev_diag_le {g : Germ Unit Unit ℂ_[ℓ]} (h : g () ∈ integral Unit) (l : ‖t‖ < 1) (j) : ‖ev (diag ι g j) t‖ ≤ ‖t j‖ := by
  rw [diag_apply, ev_pull (fun _ => X_within j) h l]
  simpa using ev_deep (t := fun _ => t j) h (by simpa using (norm_le_pi_norm t j).trans l.le) (mem_deep_one.2 (g.const ()))
theorem ev_diag_inv {g h : Germ Unit Unit ℂ_[ℓ]} (a : g () ∈ integral Unit) (b : h () ∈ integral Unit) (e : g.comp h = .id) (l : ‖t‖ < 1) (j) :
    ev (diag ι g j) (fun j => ev (diag ι h j) t) = t j := by
  rw [← ev_pull (diag_within b) (diag_within a j) l, ← Germ.comp_apply, diag_comp, e]; simp

theorem ev_θ (x : Pt ι) (j) : ev (diag ι E.θ j) (E.τ x) = coordAt 0 x j := ev_diag_inv E.θ_int E.η_int E.θ_η (coordAt_lt 0 x) j
theorem τ_lt (x : Pt ι) : ‖E.τ x‖ < 1 := (ev_germ_le (diag_within E.η_int) (coordAt_lt 0 x)).trans_lt (coordAt_lt 0 x)
theorem norm_τ (x : Pt ι) (j) : ‖E.τ x j‖ = ‖coordAt 0 x j‖ :=
  (ev_diag_le E.η_int (coordAt_lt 0 x) j).antisymm (E.ev_θ x j ▸ ev_diag_le E.θ_int (E.τ_lt x) j)
@[simp] theorem τ_zero : E.τ (0 : Pt ι) = 0 := by ext; simp [τ]
theorem exists_τ (l : ‖t‖ < 1) : ∃ x, E.τ x = t := (exists_coordAt 0 ((ev_germ_le (diag_within E.θ_int) l).trans_lt l)).imp fun x e =>
  funext fun j => by rw [τ, e, ev_diag_inv E.η_int E.θ_int E.η_θ l]

def fn (F : MvPowerSeries ι ℂ_[ℓ]) (x : Pt ι) : ℂ_[ℓ] := ev F (E.τ x)

theorem fn_mem (h : F ∈ integral ι) : E.fn F ∈ characterClosureSubring (lev ι 0) := characterClosureSubring.ev (fun j => characterClosureSubring.ev (characterClosureSubring.coord 0) (coordAt_zero 0) (diag_within E.η_int j)) E.τ_zero h
theorem exists_fn (h : f ∈ characterClosureSubring (lev ι 0)) : ∃ F ∈ integral ι, E.fn F = f :=
  let ⟨F, i, e⟩ := characterClosureSubring.exists_ev h
  ⟨_, pull_within (diag_within E.θ_int) i, funext fun x => by simp only [fn, ev_pull (diag_within E.θ_int) i (E.τ_lt x), ev_θ, e]⟩
@[simp] theorem fn_zero (F : MvPowerSeries ι ℂ_[ℓ]) : E.fn F 0 = constantCoeff F := by simp [fn]
theorem fn_mul {G} (a : F ∈ integral ι) (b : G ∈ integral ι) : E.fn (F * G) = E.fn F * E.fn G := funext fun x => ev_mul (bdd a) (bdd b) (E.τ_lt x)
theorem fn_pull {ψ : Germ ι κ ℂ_[ℓ]} (h : ∀ j, ψ j ∈ integral ι) {F} (m : F ∈ integral κ) (x) : E.fn (ψ.pull F) x = ev F fun j => E.fn (ψ j) x := ev_pull h m (E.τ_lt x)
theorem fn_comb {F : κ → MvPowerSeries ι ℂ_[ℓ]} (h : ∀ j, F j ∈ integral ι) (v : κ → Cl) : E.fn (∑ j, (v j : ℂ_[ℓ]) • F j) = comb (E.fn <| F ·) v :=
  funext fun x => (ev_sum (fun j => (bounded ι).smul_mem (bdd (h j)) _) (E.τ_lt x)).trans (by simp only [ev_smul]; rfl)

def mat (B : Matrix κ ι ℚ_[ℓ]) : Germ ι κ ℂ_[ℓ] := (diag κ E.exp).comp ((linearGerm B).comp (diag ι E.log))

theorem log_mat (B : Matrix κ ι ℚ_[ℓ]) : (diag κ E.log).comp (E.mat B) = (linearGerm B).comp (diag ι E.log) := by
  rw [mat, ← Germ.comp_assoc, diag_comp, log_exp, diag_id, Germ.id_comp]
theorem mat_eq {B : Matrix κ ι ℚ_[ℓ]} {ψ} (h : (diag κ E.log).comp ψ = (linearGerm B).comp (diag ι E.log)) : E.mat B = ψ := by
  rw [mat, ← h, ← Germ.comp_assoc, diag_comp, exp_log, diag_id, Germ.id_comp]
theorem mat_mul {μ : Type} [Fintype μ] (A : Matrix μ κ ℚ_[ℓ]) (B : Matrix κ ι ℚ_[ℓ]) : E.mat (A * B) = (E.mat A).comp (E.mat B) := E.mat_eq <| by
  rw [← Germ.comp_assoc, log_mat, Germ.comp_assoc, log_mat, ← Germ.comp_assoc, Germ.ofMatrix_comp, ← Matrix.map_mul]
@[simp] theorem mat_one [DecidableEq ι] : E.mat (1 : Matrix ι ι _) = .id := E.mat_eq (by simp [linearGerm])
theorem mat_over (B : Matrix κ ι ℚ_[ℓ]) (l : E.coef ≤ 𝕜) (j) : E.mat B j ∈ rational ι 𝕜 := rational_mono l <|
  pull_within (fun i => pull_within (diag_within E.log_over) (ofMatrix_within (fun _ _ => algebraMap_inC _) i)) (diag_within E.exp_over j)

variable {B : Matrix κ ι ℚ_[ℓ]} (h : ∀ i j, ‖B i j‖ ≤ 1)
include h

theorem mat_spec (j) : E.mat B j ∈ integral ι ∧ ∀ x, E.fn (E.mat B j) x = E.τ (lin B x) j := by
  obtain ⟨ψ, i, e, v⟩ := exists_power h
  obtain ⟨Ω, o⟩ := E.period
  have p {ι : Type} [Finite ι] (j) : (diag ι E.log).comp (diag ι E.η) j = Ω • diag ι logOne j := by rw [diag_comp, diag_apply, o, map_smul, diag_apply]
  have : ((diag κ E.log).comp (diag κ E.η)).comp ψ = (linearGerm B).comp ((diag ι E.log).comp (diag ι E.η)) := Germ.ext fun j => by
    rw [Germ.comp_apply, p, map_smul, ← Germ.comp_apply, e]; simp only [Germ.ofMatrix_comp_apply, p, Finset.smul_sum, smul_comm Ω]
  rw [E.mat_eq (ψ := ((diag κ E.η).comp ψ).comp (diag ι E.θ)) (by simpa only [Germ.comp_assoc, diag_comp E.η, η_θ, diag_id, Germ.comp_id] using congr(($this).comp (diag ι E.θ)))]
  have a := pull_within i (diag_within E.η_int j)
  refine ⟨pull_within (diag_within E.θ_int) a, fun x => (E.fn_pull (diag_within E.θ_int) a x).trans ?_⟩
  simp only [fn, ev_θ, ev_pull i (diag_within E.η_int j) (coordAt_lt 0 x), v]; rfl

theorem mat_int (j) : E.mat B j ∈ integral ι := (E.mat_spec h j).1
theorem fn_mat {F} (m : F ∈ integral κ) : E.fn ((E.mat B).pull F) = fun x => E.fn F (lin B x) := funext fun x => by
  simp only [E.fn_pull (E.mat_int h) m, (E.mat_spec h _).2]; rfl

end Curve
end SteinbergForms.Local.LocalThetaSections
