import Gln.Results.Clauses.AbelianVarieties.Statements.Statement
import Gln.Results.Clauses.AbelianVarieties.AbstractNumberField.TateModuleTransport

set_option autoImplicit false

noncomputable section
namespace MainClauses.ArithmeticGeometry.Field
open CategoryTheory AlgebraicGeometry MonObj Matrix NumberField IsDedekindDomain MainClauses.AbelianCuspForms MainClauses.ArithmeticGeometry.Model

section geometry
variable {K F k : Type} [Field K] [Field F] [Field k] {σ : K ≃+* F} {A' B' : AbelianVariety K} {A B : AbelianVariety F}

theorem Link.isMonHom (l : Link σ A' A) (m : Link σ B' B) (f : A.X ⟶ B.X) (_ : IsMonHom f) : IsMonHom (l.b.map m.b f) := by
  have one (T') : (1 : T' ⟶ A'.X) ≫ l.b.map m.b f = 1 := by
    obtain ⟨T, ⟨a⟩⟩ := Along.exists_right σ T'
    rw [← (l.points a).map_one]
    exact (a.map_comp ..).symm.trans ((congrArg _ (MonObj.one_comp f)).trans (m.points a).map_one)
  have mul (T') (x y : T' ⟶ A'.X) : (x * y) ≫ l.b.map m.b f = x ≫ l.b.map m.b f * y ≫ l.b.map m.b f := by
    obtain ⟨T, ⟨a⟩⟩ := Along.exists_right σ T'
    obtain ⟨x, rfl⟩ := (l.points a).surjective x
    obtain ⟨y, rfl⟩ := (l.points a).surjective y
    rw [← map_mul]
    exact (a.map_comp ..).symm.trans ((congrArg _ (MonObj.mul_comp x y f)).trans
      ((m.mul a _ _).trans (congrArg₂ (· * ·) (a.map_comp ..) (a.map_comp ..))))
  refine ⟨by rw [one_eq_one, one_eq_one, one], ?_⟩
  rw [mul_eq_mul, mul_eq_mul, mul, MonObj.comp_mul, CartesianMonoidalCategory.tensorHom_fst, CartesianMonoidalCategory.tensorHom_snd]

def Link.centreMap (l : Link σ A' A) (e : A.Centre) : A'.Centre :=
  ⟨l.b.map l.b e.1, l.isMonHom l _ e.2.1, fun f hf => by
    have c := congrArg (l.b.map l.b) (e.2.2 _ (l.symm.isMonHom l.symm f hf))
    rwa [l.b.map_comp l.b, l.b.map_comp l.b, show l.b.map l.b (l.symm.b.map l.symm.b f) = f from (l.b.equiv l.b).right_inv f] at c⟩

def Link.centre (l : Link σ A' A) : A.Centre ≃ A'.Centre :=
  ⟨l.centreMap, l.symm.centreMap, fun e => Subtype.ext ((l.b.equiv l.b).left_inv e.1), fun e => Subtype.ext ((l.b.equiv l.b).right_inv e.1)⟩

theorem Link.simple (l : Link σ A' A) (s : A.Simple) : A'.Simple := by
  refine ⟨fun h => s.1 ((l.points l.b).map_eq_one_iff.1 (l.b.map_id.trans h)), fun B' f hf c => ?_⟩
  obtain ⟨B, ⟨m⟩⟩ := exists_link σ.symm B'
  refine (s.2 B _ (m.isMonHom l.symm f hf) (by rw [Along.map_left]; infer_instance)).imp (l.symm.points m.b).map_eq_one_iff.1 fun i => ?_
  have j : IsIso (m.b.map l.symm.b f).left := ((Over.forget _).mapIso (@asIso _ _ _ _ _ i)).isIso_hom
  rw [Along.map_left, isIso_comp_left_iff, isIso_comp_right_iff] at j
  have : IsIso ((Over.forget _).map f) := j
  exact isIso_of_reflects_iso f (Over.forget _)

variable (σ) in
def PairLink (P' : Pair K k) (P : Pair F k) : Prop := ∃ l : Link σ P'.A P.A, ∀ e, P'.φ (l.centre e) = P.φ e

variable {P' Q' : Pair K k} {P Q : Pair F k}

theorem PairLink.symm : PairLink σ P' P → PairLink σ.symm P P' := fun ⟨l, h⟩ =>
  ⟨l.symm, fun e => (h _).symm.trans (congrArg P'.φ (l.centre.right_inv e))⟩

variable (σ P) in
theorem exists_pairLink : ∃ P', PairLink σ P' P := by
  obtain ⟨A', ⟨l⟩⟩ := exists_link σ P.A
  exact ⟨⟨A', l.simple P.simple, fun e => P.φ (l.symm.centreMap e),
    fun e h => P.map_one _ ((congrArg (l.symm.b.map l.symm.b) h).trans l.symm.b.map_id),
    fun a b c h => P.map_add _ _ _ ((congrArg (l.symm.b.map l.symm.b) h).trans (l.symm.mul ..)),
    fun a b c h => P.map_mul _ _ _ ((congrArg (l.symm.b.map l.symm.b) h).trans (Along.map_comp ..))⟩,
    l, fun e => congrArg P.φ (l.centre.left_inv e)⟩

theorem PairLink.isogenous : PairLink σ P' P → PairLink σ Q' Q → P.Isogenous Q → P'.Isogenous Q' := fun ⟨l, h⟩ ⟨m, h'⟩ ⟨f, hf, _, _, c⟩ => by
  refine ⟨l.b.map m.b f, l.isMonHom m f hf, by rw [Along.map_left]; infer_instance, by rw [Along.map_left]; infer_instance, fun e e' q => ?_⟩
  obtain ⟨e, rfl⟩ := l.centre.surjective e
  obtain ⟨e', rfl⟩ := m.centre.surjective e'
  rw [h, h']
  exact c e e' ((l.b.equiv m.b).injective ((l.b.map_comp l.b m.b _ _).trans (q.trans (l.b.map_comp m.b m.b _ _).symm)))

end geometry

variable {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F] {σ : K ≃+* F} {θ : GaloisGroup K ≃* GaloisGroup F}
  {ℓ n : ℕ} [Fact ℓ.Prime] {s' : Rep K ℓ n} {s : Rep F ℓ n}

def pull (t : IsTransport σ θ) (s : Rep F ℓ n) : Rep K ℓ n := s.comp ⟨θ.toMonoidHom, t.continuous⟩

theorem pull_symm (t : IsTransport σ θ) (g) : s g = pull t s (θ.symm g) := congrArg s (θ.apply_symm_apply g).symm

theorem stable_iff (h : ∀ g, s' g = s (θ g)) (V) : Stable s' V ↔ Stable s V := θ.toEquiv.forall_congr fun g => by rw [h]; rfl

theorem semisimple_move (h : ∀ g, s' g = s (θ g)) (a : Semisimple s) : Semisimple s' := fun V v =>
  (a V ((stable_iff h V).1 v)).imp fun W w => ⟨(stable_iff h W).2 w.1, w.2⟩

theorem PairLink.constituent {P' : Pair K (PadicAlgCl ℓ)} {P : Pair F (PadicAlgCl ℓ)} {d : ℕ} (h : ∀ g, s' g = s (θ g)) :
    IsTransport σ θ → PairLink σ P' P → Constituent P.A P.φ d s → Constituent P'.A P'.φ d s' := fun ⟨_, hJ, c⟩ ⟨l, hl⟩ ⟨d0, i, T, j, inj, hj, r⟩ => by
  refine ⟨d0, ⟨i.1, fun V v => i.2 V ((stable_iff h V).1 v)⟩, l.transportTate hJ c T, j, inj, fun g x => ?_, fun y => (r y).trans
    (l.centre.forall_congr fun e => forall_congr' fun M => imp_congr (forall_congr' fun x => ?_) (by rw [hl]; rfl))⟩
  · rw [h]
    exact hj (θ g) x
  · exact ((closure hJ).equiv l.b).apply_eq_iff_eq.symm.trans (iff_of_eq (congrArg (_ = ·) ((closure hJ).map_comp l.b l.b _ _)))

theorem isSum_move {r : ℕ} {P' : Fin r → Pair K (PadicAlgCl ℓ)} {P : Fin r → Pair F (PadicAlgCl ℓ)} (h : ∀ g, s' g = s (θ g))
    (t : IsTransport σ θ) (l : ∀ i, PairLink σ (P' i) (P i)) : IsSum s P → IsSum s' P' := fun ⟨m, d, u, j, c, e⟩ =>
  ⟨m, d, fun i => pull t (u i), j, fun i => PairLink.constituent (fun _ => rfl) t (l i) (c i), fun g x i => by rw [h]; exact e (θ g) x i⟩

theorem weil_move (h : ∀ g, s' g = s (θ g)) (t : IsTransport σ θ) : WeilOfWeightOne s → WeilOfWeightOne s' := fun ⟨M, a, b, ψ, P, e⟩ => by
  let E := HeightOneSpectrum.equivOfRingEquiv (RingOfIntegers.mapRingEquiv σ)
  refine ⟨M, a, b, ψ, fun v => P (E v), (E.injective.tendsto_cofinite.eventually e).mono fun v hv => ?_⟩
  obtain ⟨w, rfl⟩ := E.symm.surjective v
  simp only [E.apply_symm_apply] at hv ⊢
  have q : Ideal.absNorm (E.symm w).asIdeal = Ideal.absNorm w.asIdeal :=
    Nat.card_congr (Ideal.quotientEquiv _ _ (RingOfIntegers.mapRingEquiv σ)
      (Ideal.map_comap_of_surjective _ (RingOfIntegers.mapRingEquiv σ).surjective _).symm).toEquiv
  refine ⟨fun 𝔓 p o g => ?_, fun c z hz => (hv.2 c z hz).trans (congrArg (fun x : ℕ => √(x : ℝ)) q.symm)⟩
  have := (E.symm w).isMaximal
  obtain ⟨𝔔, m, o', f⟩ := t.prime w.asIdeal 𝔓 (Ideal.IsMaximal.of_liesOver_isMaximal 𝔓 (E.symm w).asIdeal) o
  have r := hv.1 𝔔 m.isPrime o' (θ g)
  rw [h, q]
  exact ⟨fun i => r.1 fun y => by simpa using f g 1 (fun x => by simpa using i x) y, fun i => r.2 (f g _ i)⟩

theorem galoisForm_move (σ : K ≃+* F) (ℓ : ℕ) [Fact ℓ.Prime] (G : GaloisForm K ℓ) : GaloisForm F ℓ := by
  obtain ⟨θ, t⟩ := exists_transport σ
  choose down hd using exists_pairLink (k := PadicAlgCl ℓ) σ
  choose up hu using exists_pairLink (k := PadicAlgCl ℓ) σ.symm
  have sum {m r} {s : Rep F ℓ m} {P : Fin r → Pair F (PadicAlgCl ℓ)} : IsSum s P → IsSum (pull t s) fun i => down (P i) :=
    isSum_move (fun _ => rfl) t fun i => hd _
  refine ⟨fun m s => ⟨fun a => ?_, fun ⟨r, P, a⟩ => ?_⟩, fun m r r' s P P' a a' => ?_, fun P => ?_⟩
  · obtain ⟨r, P, b⟩ := (G.sum m (pull t s)).1 ⟨semisimple_move (θ := θ) (fun _ => rfl) a.1, weil_move (fun _ => rfl) t a.2⟩
    exact ⟨r, fun i => up (P i), isSum_move (pull_symm t) t.symm (fun i => hu _) b⟩
  · have b := (G.sum m (pull t s)).2 ⟨r, _, sum a⟩
    exact ⟨semisimple_move (pull_symm t) b.1, weil_move (pull_symm t) t.symm b.2⟩
  · exact (G.unique m r r' _ _ _ (sum a) (sum a')).imp fun e b i => (hd _).symm.isogenous (hd _).symm (b i)
  · obtain ⟨m, d, s, b⟩ := G.constituent (down P)
    exact ⟨m, d, pull t.symm s, PairLink.constituent (fun _ => rfl) t.symm (hd P).symm b⟩

end MainClauses.ArithmeticGeometry.Field
