import Gln.GaussianModel.RationalPoints.Construction.Fourier.HermitianMatrices
import Gln.GaussianModel.RationalPoints.Construction.Fourier.Splitting

noncomputable section
namespace GaussianFoundations.Points.Construction.Fourier
open LineBundle Module
open Pic (Mor quad pair form)
variable {k : Type} [Field k] [Ground k] {F X Y : Type} [Variety k X] [Variety k Y] {n K : ℕ} {c q : ℤ}

def poincare (n : ℕ) (φ ψ : X → M k) : LineBundle X := (ofMap fun p => n • φ p - ψ p) / ofMap fun p => n • φ p

theorem pull_poincare {f : Y → X} (m : Morphism f) {φ ψ : X → M k} (a : Morphism φ) (b : Morphism ψ) :
    pull f m (poincare n φ ψ) = poincare n (fun p => φ (f p)) fun p => ψ (f p) := by simp (disch := fun_prop) only [poincare, map_div, pull_ofMap]

theorem cls_poincare (φ ψ : Mor X) : (poincare n φ.1 ψ.1).cls = quad ψ - n • pair φ ψ := by
  change quad (n • φ - ψ) - quad (n • φ) = _; simp [Pic.quad_sub]; abel

theorem quad_zsmul (φ : Mor X) (m : ℤ) : quad (m • φ) = m ^ 2 • quad φ := by rw [← Int.cast_smul_eq_zsmul GaussianInt, Pic.quad_smul]; simp [sq]

omit [Ground k] [Variety k X] in
theorem composed_span {α : Type} (z : F → X) (f : α → X → k) : composed z (.span k (.range f)) = .span k (.range fun a i => f a (z i)) := by
  rw [composed, Submodule.map_span, ← Set.range_comp]; rfl

def Global (Θ : LineBundle (X × Y)) (r : ℕ) (y : Pic Y) : Prop := ∃ f : Fin r → X × Y → k,
  (∀ i, f i ∈ (Θ * pull Prod.snd (by fun_prop) y.out).sec) ∧ ∀ w, (pull (·, w) (by fun_prop) Θ).sec = .span k (.range fun i s => f i (s, w))

theorem global_of_cls (ξ : LineBundle X) [FiniteDimensional k ξ.sec] {Θ : LineBundle (X × Y)} {y : Pic Y} {τ : X × Y → X} (m : Morphism τ) (τ' : Y → X → X)
    (m' : ∀ w, Morphism (τ' w)) (l : ∀ s w, τ' w (τ (s, w)) = s) (r : ∀ s w, τ (τ' w s, w) = s)
    (e : Θ.cls + Pic.pull Prod.snd (by fun_prop) y = Pic.pull τ m ξ.cls) : Global Θ (finrank k ξ.sec) y := by
  obtain ⟨c, a, n⟩ := (cls_eq_iff (ξ := Θ * pull Prod.snd (by fun_prop) y.out) (η := pull τ m ξ)).1 (by simpa)
  let B := finBasis k ξ.sec
  have s : ξ.sec = .span k (.range fun i => (B i).1) := by
    conv_lhs => rw [← ξ.sec.map_subtype_top, ← B.span_eq, Submodule.map_span, ← Set.range_comp]
    rfl
  refine ⟨fun i p => c p * (B i).1 (τ p), fun i => mem_cast (mul_mem a (comp_mem (B i).2 τ)) (div_mul_cancel ..), fun w => ?_⟩
  have h := sec_mul_eq (comp_mem a (·, w)) (fun _ => n _) (pull (fun s => τ (s, w)) (by fun_prop) ξ)
  rw [sec_pull_eq ξ _ (τ' w) (l · w) (r · w) (m' w), congrArg (composed _) s, composed_span, scaled, Submodule.map_span, ← Set.range_comp] at h
  exact .trans (by simp) h

theorem Global.spanned {Θ : LineBundle (X × Y)} {r y} (h : Global Θ r y) (z : F → X) {ζ} (e : ∀ i, pull (z i, ·) (by fun_prop) Θ = ζ) :
    Spanned (fun w => composed z (pull (·, w) (by fun_prop) Θ).sec) r (ζ.cls + y) :=
  let ⟨f, m, s⟩ := h; ⟨ζ * y.out, Fin r, inferInstance, fun a w i => f a (z i, w), by simp, by simp,
    fun a i => mem_cast (comp_mem (m a) (z i, ·)) (by simp [e]), fun w => by simp only [s, composed_span]⟩

theorem cls_poincare_zero (ψ : Mor X) : (poincare n (fun _ => 0) ψ.1).cls = quad ψ := (cls_poincare 0 ψ).trans (by simp)

theorem poincare_torsion (s : torsion k n) (ψ : X → M k) : poincare n (fun _ => s.1) ψ = poincare n (fun _ => 0) ψ := by
  simp only [poincare, mem_torsion.1 s.2, smul_zero]

theorem twist_eq (u : M k) : twist n u = poincare n (fun s => s) fun _ => u := rfl

section
variable {ξ : LineBundle (M k)}

def family (ξ : LineBundle (M k)) (n K : ℕ) (ε : ℤ) : LineBundle (M k × M k) := pull Prod.fst (by fun_prop) ξ * poincare n Prod.fst (K • ·.2) ^ ε

theorem pull_family (ε w m) : pull (·, w) m (family ξ n K ε) = ξ * twist n (K • w) ^ ε := by simp (disch := fun_prop) [family, pull_poincare, twist_eq]

theorem global_family {b} (e : ξ.cls = q • quad Mor.id + pair Mor.id (Mor.const b)) (v : K = q * c) (ε : ℤ) :
    Global (family ξ n K ε) (finrank k ξ.sec) ((q * (n * ε * c) ^ 2 - ε * K ^ 2) • quad Mor.id - (n * ε * c) • pair Mor.id (Mor.const b)) := by
  refine global_of_cls ξ (τ := fun p => p.1 - (n * ε * c) • p.2) (by fun_prop) (fun w s => s + (n * ε * c) • w) (by fun_prop) (by simp) (by simp) ?_
  let s : Mor (M k × M k) := Mor.comp (f := Prod.fst) (by fun_prop) Mor.id
  let w : Mor (M k × M k) := Mor.comp (f := Prod.snd) (by fun_prop) Mor.id
  have p : (poincare n Prod.fst fun p : M k × M k => K • p.2).cls = _ := cls_poincare s (K • w)
  have t (m) : Mor.comp (f := fun p : M k × M k => p.1 - (n * ε * c) • p.2) m Mor.id = s - (n * ε * c) • w := rfl
  simp only [family, cls_mul, cls_zpow, cls_pull, p, e, map_add, map_sub, map_zsmul, Pic.pull_quad, Pic.pull_pair, t, Mor.comp_const, Pic.quad_sub,
    ← natCast_zsmul w, quad_zsmul, AddMonoidHom.sub_apply, AddMonoidHom.smul_apply, v]
  simp only [s, w]; module

theorem spanned_values (t : n • ξ.cls = n • q • quad Mor.id) (d : ξ.deg = 2 * q) (v : K = q * c) (ε : ℤ) :
    Spanned (fun w => composed ((↑) : torsion k n → M k) (ξ * twist n (K • w) ^ ε).sec) (finrank k ξ.sec) ((q * (n * ε * c) ^ 2) • quad Mor.id) := by
  obtain ⟨b, e⟩ := exists_pair (x := ξ.cls - q • quad Mor.id) (by simp [show Pic.deg ξ.cls = _ from d, mul_comm])
  have := (global_family (n := n) (eq_add_of_sub_eq' e) v ε).spanned ((↑) : torsion k n → M k) (ζ := poincare n (fun _ => 0) (K • Mor.id).1 ^ ε) fun s => by
    simp (disch := fun_prop) [family, pull_poincare, poincare_torsion]; rfl
  simp only [pull_family] at this
  convert this using 1
  rw [cls_zpow, cls_poincare_zero, ← natCast_zsmul, quad_zsmul, ← e]; linear_combination (norm := module) (ε * c) • t

end

variable {ξ : LineBundle (Fin 2 → M k)} {Q : Herm (Fin 2)}

def twisted (ξ : LineBundle (Fin 2 → M k)) (n K : ℕ) (ε : ℤ) (p : Fin 2 → M k) : LineBundle (Fin 2 → M k) :=
  ξ * box (twist n (K • p 0) ^ ε) (twist n (K • p 1) ^ ε)

theorem along_smul (h : ξ.HasMatrix Q) (t : n • ξ.cls = n • Pic.L k Q) (φ : Fin 2 → Mor X) (m : ℤ) : along ((n * m) • φ) ξ.cls = (n * m) ^ 2 • form φ Q := by
  obtain ⟨b, e⟩ := HasMatrix.iff_mem.1 h
  have z : n • along φ (Pic.ofPoint b) = 0 := by rw [← map_nsmul, e, smul_sub, t, sub_self, map_zero]
  rw [eq_add_of_sub_eq' e.symm, map_add, along_L, Pic.form_zsmul]
  simp only [along_ofPoint, Fin.sum_univ_two, Pi.smul_apply, map_zsmul, AddMonoidHom.smul_apply] at z ⊢
  linear_combination (norm := module) m • z

theorem spanned_twisted [FiniteDimensional k ξ.sec] (h : ξ.HasMatrix Q) (t : n • ξ.cls = n • Pic.L k Q) (v : K = det Q * c) (ε : ℤ) :
    Spanned (fun p => composed (fun i : torsion k n × torsion k n => ![i.1.1, i.2.1]) (twisted ξ n K ε p).sec) (finrank k ξ.sec)
      (Pic.L k ((det Q * (n * ε * c) ^ 2) • adj Q)) := by
  let s (j : Fin 2) : Mor ((Fin 2 → M k) × (Fin 2 → M k)) := Mor.comp (f := Prod.fst) (by fun_prop) (Mor.proj j)
  let w (j : Fin 2) : Mor ((Fin 2 → M k) × (Fin 2 → M k)) := Mor.comp (f := Prod.snd) (by fun_prop) (Mor.proj j)
  let φ : Fin 2 → Mor (Fin 2 → M k) := (n * -(ε * c)) • fun l => ∑ i, adj Q l i • Mor.proj i
  let ψ (l) := ∑ i, adj Q l i • (n * -(ε * c)) • w i
  have e (p l) : (ψ l).1 p = (φ l).1 p.2 := by simp only [ψ, smul_comm _ (n * -(ε * c)), ← Finset.smul_sum]; simp [φ, w, add_comm]
  have g : Global (pull Prod.fst (by fun_prop) ξ * ∏ j, poincare n (s j).1 (K • w j).1 ^ ε) (finrank k ξ.sec) (along φ ξ.cls - ∑ j, ε • quad (K • Mor.proj j)) := by
    refine global_of_cls ξ (.pi fun j => ((s + ψ) j).2) (fun w s j => s j - (φ j).1 w) (by fun_prop) (by simp [s, e]) (by simp [s, e]) ?_
    have a : Pic.pull Prod.snd (by fun_prop) (along φ ξ.cls) = along ψ ξ.cls := (Pic.pull_pull ..).trans (pull_eq_along _ _ (fun p l => (e p l).symm) _)
    have b (j m) : Mor.comp (f := Prod.snd) m (K • Mor.proj j) = K • w j := rfl
    rw [← along, along_add h, map_sub, a, cls_mul, cls_pull, pull_eq_along _ s (by intros; rfl)]
    simp only [show ∀ j, ∑ l, Q j l • ψ l = _ from smul_adj Q _, cls_prod, cls_zpow, cls_poincare]
    simp only [Fin.sum_univ_two, map_add, map_zsmul, map_nsmul, Pic.pull_quad, b]
    simp only [← natCast_zsmul, v]; module
  have := g.spanned (fun i : torsion k n × torsion k n => ![i.1.1, i.2.1]) (ζ := ∏ j, poincare n (fun _ => 0) (K • Mor.proj j).1 ^ ε) fun i => by
    simp only [map_mul, map_prod, map_zpow, pull_poincare _ (Mor.morphism _) (Mor.morphism _)]; simp [s, poincare_torsion]; rfl
  convert this using 1
  · funext p; congr 2
    simp only [map_mul, map_prod, map_zpow, pull_poincare _ (Mor.morphism _) (Mor.morphism _)]
    simp (disch := fun_prop) [twisted, box, twist_eq, pull_poincare, s, w]
  · simp only [cls_prod, cls_zpow, cls_poincare_zero]
    rw [add_sub_cancel, along_smul h t, ← Pic.pull_L_eq (f := fun p j => M.row (adj Q j) p) (by fun_prop) _ (by simp [M.rows, M.row]), Pic.pull_L _ (adj Q).entry (by intros; rfl), pull_adj]
    simp only [map_zsmul]; module

end GaussianFoundations.Points.Construction.Fourier
