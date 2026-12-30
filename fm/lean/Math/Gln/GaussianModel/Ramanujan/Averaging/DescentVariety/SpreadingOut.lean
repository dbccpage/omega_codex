import Gln.GaussianModel.Ramanujan.Averaging.DescentVariety.RingAction
import Gln.GaussianModel.Ramanujan.Variety.Dimension.ClosedMaps

namespace RamanujanBound.Average.Roots

open CategoryTheory Variety Function Stage

noncomputable section

variable {k : Type} [Field k] {P : Variety k} {B : P.Params} {R : Roots B} {n : ℕ} {I : Ideal P.A} (G : Graph (horizontal B I) n)
  {C : Type} [SmallCategory C] [Abelian C] {K : Type} [Field K] [Linear K C] {a : Fin R.s → K} {M N : P.Sheaf C}

theorem mem_of_lines {V : Subring (R.stage n).A} (base : ∀ a, (R.toBase n).ring a ∈ V) (line : ∀ i σ, (R.lines n i).val σ ∈ V)
    (new : ∀ j, (coord R.Q j).val ∈ V) (w) : w ∈ V :=
  mem_of_coord (fun a => (Subring.closure_le (t := V.comap (R.Q.fst _).ring)).2
    (by rintro _ (⟨a, rfl⟩ | ⟨p, rfl⟩); exacts [base a, line p.1 p.2]) (R.generate.ge (Subring.mem_top a))) new w

variable (M) in
def scal : K →+* Module.End P.A M.el where
  toFun c := (c • 𝟙 M : M ⟶ M).el.hom
  map_one' := GrMod.linear_ext (by simp)
  map_mul' c d := GrMod.linear_ext fun g m => by
    simp only [Module.End.mul_apply, GrMod.modMap_of, ← ModuleCat.comp_apply, ← Functor.map_comp]
    simp [mul_smul]
  map_zero' := by simp
  map_add' := by simp [add_smul]

theorem scal_of (c : K) {A g} (f : A ⟶ M.obj g) (m) : scal M c (M.of (FreydMitchellEmbedding C) g ((FreydMitchellEmbedding C).map f m)) = M.of (FreydMitchellEmbedding C) g ((FreydMitchellEmbedding C).map (c • f) m) :=
  (GrMod.modMap_of ..).trans (by rw [← ModuleCat.comp_apply, ← Functor.map_comp]; simp)

theorem scal_of' (c : K) {g} (m) : scal M c (M.of (FreydMitchellEmbedding C) g m) = M.of (FreydMitchellEmbedding C) g ((FreydMitchellEmbedding C).map (c • 𝟙 _) m) := GrMod.modMap_of ..

variable [Algebra k K]

variable (R I a M) in
structure OnFibre : Prop where
  scalar : Scalar K M
  saturated : P.SaturatedOn (horizontal B I) M.el
  eqn (v) (g) : M.act g (B.deg (B.block v) + g) (B.eqn v) = (R.sym v).aeval a • M.act g _ (B.lead (B.block v))

namespace OnFibre

variable (h : R.OnFibre I a M) (h' : R.OnFibre I a N)

include h in
theorem torsion {x} (t : x ∈ P.torsion P.A) (m : M.el) : x • m = 0 :=
  h.saturated.eq_zero fun z _ => (mem_torsion_iff_forms.1 t z).imp fun _ e => ⟨e.1, by rw [← smul_assoc, e.2, zero_smul]⟩

variable [P.Projective] [P.Integral]

include h in
theorem exists_ring : ∃ ρ : (R.stage n).A →+* Module.End P.A M.el, (∀ x m, ρ ((R.toBase n).ring x) m = x • m) ∧
    (∀ i m, ρ ((R.lines n i).val 0) m = R.first i • m ∧ ρ ((R.lines n i).val 1) m = scal M (a i) (R.first i • m)) ∧
    ∀ j z m, (G.bot z).val • ρ (coord R.Q j).val m = (G.top z j).val • m := by
  choose u hu using fun j => exists_frac h.saturated G.avoids (G.top · j |>.val) fun z w => h.torsion (G.bot_mul_top z w j)
  let E := Subring.centralizer (Set.centralizer (.range (scal (K := K) M)))
  let : CommRing E := { E.toRing with
    mul_comm := fun x y => Subtype.ext <| Set.centralizer_centralizer_comm_of_comm
      (by rintro _ ⟨c, rfl⟩ _ ⟨d, rfl⟩ -; exact (Commute.all c d).map _) _ x.2 _ y.2 }
  let φ : P.A →+* E := (algebraMap P.A _).codRestrict E fun x _ _ => (Algebra.commutes ..).symm
  let σ : K →+* E := (scal M).codRestrict E fun c => Set.subset_centralizer_centralizer ⟨c, rfl⟩
  let v (j) : E := ⟨u j, fun f _ => LinearMap.ext fun m => h.saturated.cancel G.avoids fun z => by
    rw [Module.End.mul_apply, Module.End.mul_apply, ← map_smul, hu, hu, map_smul]⟩
  have e : φ.comp (algebraMap k _) = σ.comp (algebraMap k K) := RingHom.ext fun c => Subtype.ext <| GrMod.linear_ext fun g m =>
    (M.smul_of (FreydMitchellEmbedding C) (SetLike.algebraMap_mem_graded _ c) (zero_add g) m).trans (by rw [h.scalar]; exact (scal_of' ..).symm)
  obtain ⟨ψ, base, line⟩ := R.lift φ (σ ∘ a) fun v => by
    rw [e, ← MvPolynomial.eval₂_comp_left]
    refine Subtype.ext (GrMod.linear_ext fun g m => ?_)
    change B.eqn v • _ = scal M ((R.sym v).aeval a) (B.lead (B.block v) • _)
    rw [Module.End.one_apply, M.smul_of _ (B.eqn_mem v) rfl, M.smul_of _ (B.lead_mem _) rfl, scal_of, h.eqn]
  refine ⟨E.subtype.comp (ev ψ v), fun x m => congr($((ev_fst ψ v _).trans (base x)).1 m), fun i m =>
    ⟨congr($((ev_fst ψ v _).trans (line i).1).1 m), congr($((ev_fst ψ v _).trans (line i).2).1 m)⟩, fun j => ?_⟩
  rw [RingHom.comp_apply, ev_coord]
  exact hu j

def ρ : (R.stage n).A →+* Module.End P.A M.el := (h.exists_ring G).choose

theorem ρ_base (x m) : h.ρ G ((R.toBase n).ring x) m = x • m := (h.exists_ring G).choose_spec.1 x m
theorem ρ_zero (i m) : h.ρ G ((R.lines n i).val 0) m = R.first i • m := ((h.exists_ring G).choose_spec.2.1 i m).1
theorem ρ_one (i m) : h.ρ G ((R.lines n i).val 1) m = scal M (a i) (R.first i • m) := ((h.exists_ring G).choose_spec.2.1 i m).2
theorem ρ_coord (j z m) : (G.bot z).val • h.ρ G (coord R.Q j).val m = (G.top z j).val • m := (h.exists_ring G).choose_spec.2.2 j z m

theorem ρ_natural (f : M.el →ₗ[P.A] N.el) (e : ∀ (c : K) m, f (scal M c m) = scal N c (f m)) (x) : ∀ m, f (h.ρ G x m) = h'.ρ G x (f m) := by
  let V : Subring (R.stage n).A :=
    { carrier := {x | ∀ m, f (h.ρ G x m) = h'.ρ G x (f m)}
      one_mem' := by simp
      zero_mem' := by simp
      neg_mem' := by simp
      add_mem' := by simp +contextual
      mul_mem' := by simp +contextual }
  refine mem_of_lines (V := V) (fun x m => ?_) (fun i => Fin.forall_fin_two.2 ⟨fun m => ?_, fun m => ?_⟩) (fun j m => ?_) x
  · rw [ρ_base, ρ_base, map_smul]
  · rw [ρ_zero, ρ_zero, map_smul]
  · rw [ρ_one, ρ_one, e, f.map_smul]
  · exact h'.saturated.cancel G.avoids fun z => by rw [← f.map_smul, ρ_coord, ρ_coord, map_smul]

theorem ρ_mem {g x} (hx : x ∈ (R.stage n).deg g) : ∀ d, ∀ m ∈ M.el.deg d, h.ρ G x m ∈ M.el.deg (R.δ G g + d) := by
  let V (g) : AddSubgroup (R.stage n).A :=
    { carrier := {x | ∀ d, ∀ m ∈ M.el.deg d, h.ρ G x m ∈ M.el.deg (R.δ G g + d)}
      zero_mem' := by simp
      neg_mem' := by simp
      add_mem' := fun a b d m hm => by simpa using add_mem (a d m hm) (b d m hm) }
  have : SetLike.GradedMonoid V :=
    { one_mem := fun d m hm => by simpa
      mul_mem := fun _ _ _ _ a b d m hm => by simpa [add_assoc] using a _ _ (b d m hm) }
  have first (i) {d m} (hm : m ∈ M.el.deg d) : R.first i • m ∈ M.el.deg (R.δ G ((R.L i).deg, (0 : ℤ)) + d) :=
    M.el.smul_mem' (R.first_mem i) hm (by rw [δ_mk, zero_smul, add_zero])
  refine (mem_parts (V := V) hx).1 <| mem_of_lines (map_mem_parts _ fun g x hx d m hm => ?_)
    (fun i σ => (mem_parts (System.mem _ σ)).2 fun d m hm => ?_) (fun j => (mem_parts (Form.mem _)).2 fun d m hm => ?_) x
  · rw [ρ_base, δ_deg]; exact M.el.smul_mem hx hm
  · obtain rfl | rfl : σ = 0 ∨ σ = 1 := by omega
    · rw [ρ_zero]; exact first i hm
    · rw [ρ_one]; exact Mod.Hom.map_mem _ (first i hm)
  · refine h.saturated.mem_deg fun z hz => ⟨_, G.bot_notMem ⟨z, hz⟩, ?_⟩
    rw [ρ_coord, show R.δ G (coord R.Q j).deg = _ from R.δ_mk G 0 1]
    exact M.el.smul_mem' (Form.mem _) hm (by simp [G.deg_top, add_assoc])

abbrev action : Action (R.stage n) (R.δ G) M :=
  ⟨h.ρ G, fun hx => h.ρ_mem G hx _ _, fun x r m => (h.ρ_natural G h (M.op (FreydMitchellEmbedding C) r).hom (fun _ _ => (GrMod.modMap_op ..).symm) x m).symm⟩

def spread : (R.stage n).Sheaf C := (h.action G).sheaf

def spreadMap (f : M ⟶ N) : h.spread G ⟶ h'.spread G := (h.action G).hom (h'.action G) f <| h.ρ_natural G h' _ fun c m => by
  have : (c • 𝟙 M) ≫ f = f ≫ (c • 𝟙 N) := by simp
  have := congr(GrMod.modMap (FreydMitchellEmbedding C) $this m)
  rwa [GrMod.modMap_comp, GrMod.modMap_comp] at this

theorem of_act {b c x} (hx : x ∈ (R.stage n).deg (c - b)) (m) :
    M.of (FreydMitchellEmbedding C) (R.δ G c) ((FreydMitchellEmbedding C).map ((h.action G).sheaf.act b c x) m) = h.ρ G x (M.of (FreydMitchellEmbedding C) (R.δ G b) m) := by
  rw [Action.sheaf_act _ hx, Action.of_act]

def resIso : R.res (h.spread G) ≅ M :=
  GrMod.isoMk (E := R.res (h.action G).sheaf) (fun g => eqToIso (congrArg M.obj (R.δ_deg G g))) <| GrMod.Hom.comm <|
    GrMod.homMk (E := R.res (h.action G).sheaf) (F := M) (fun g => eqToHom (congrArg M.obj (R.δ_deg G g))) fun b c x hx => of_ext M fun m => by
      have e {g g'} (e : g = g') (m) : M.of (FreydMitchellEmbedding C) g' ((FreydMitchellEmbedding C).map (eqToHom (congrArg M.obj e)) m) = M.of (FreydMitchellEmbedding C) g m := by subst e; simp
      rw [Functor.map_comp, Functor.map_comp, ModuleCat.comp_apply, ModuleCat.comp_apply, M.of_act _ hx, GrMod.restrict_act _ _ _ _ hx]
      erw [e (R.δ_deg G b), e (R.δ_deg G c), h.of_act G (map_sub (R.toBase n).deg c b ▸ Map.map_mem _ hx), ρ_base]

@[reassoc] theorem resIso_natural (f : M ⟶ N) : R.stageRestrictionFunctor.map (h.spreadMap G h' f) ≫ (h'.resIso G).hom = (h.resIso G).hom ≫ f :=
  GrMod.hom_ext fun g => eqToHom_naturality f.app (R.δ_deg G g)

theorem lies : R.Lies G (h.spread G).el where
  kills := by
    have : G.ideal ≤ (Module.annihilator _ (h.action G).sheaf.el).comap (R.toProd n).ring := le_of_forms fun w hw => Module.mem_annihilator.2 <|
      (h.action G).smul_eq_zero (Map.map_mem _ w.mem) fun m => h.saturated.eq_zero fun z hz => by
        let q := Ideal.Quotient.mk (RingHom.ker (h.ρ G))
        have e {x y} : q x = q y ↔ ∀ m, h.ρ G x m = h.ρ G y m := Ideal.Quotient.eq.trans ((RingHom.sub_mem_ker_iff _).trans LinearMap.ext_iff)
        obtain ⟨N, eq⟩ := exists_scale (α := q.comp (R.toProd n).ring) (β := q.comp ((R.toBase n).ring.comp (ev (.id _) (G.top ⟨z, hz⟩ · |>.val))))
          (c := q ((R.toBase n).ring (G.bot ⟨z, hz⟩).val)) (d := 1) (fun a => by simp only [RingHom.comp_apply, toProd_fst, ev_fst, RingHom.id_apply])
          (fun j => by
            simp only [RingHom.comp_apply, toProd_coord, ev_coord, one_mul, ← q.map_mul, e]
            simp only [map_mul, Module.End.mul_apply, ρ_base, ρ_coord, implies_true]) w
        simp only [RingHom.comp_apply, one_pow, one_mul, ← map_pow, ← q.map_mul, e] at eq
        refine ⟨G.bot ⟨z, hz⟩ ^ N, mt (z.isPrime.mem_of_pow_mem _) (G.bot_notMem ⟨z, hz⟩), ?_⟩
        simpa only [map_mul, Module.End.mul_apply, ρ_base, h.torsion (G.ev_top _ w hw), Form.val_pow] using eq m
    exact fun a m => Module.mem_annihilator.1 (this m)
  saturated := (h.action G).saturated h.saturated fun ι s a z => by
    let J := Ideal.span (.range fun i => (s i).val)
    obtain ⟨c, irr, hc, l⟩ := (R.toBase n).exists_chart_subset (x := z) (isClosed_zeros J).isOpen_compl fun y e m =>
      let ⟨i, n⟩ := a y (Set.mem_preimage.2 (e ▸ z.2))
      n (m (Ideal.subset_span ⟨i, rfl⟩))
    obtain ⟨j, hj⟩ := G.top_notMem z
    have : (R.toBase n).ring c.val * (coord R.Q j).val ∈ J.radical := by
      rw [Ideal.radical_eq_sInf, Ideal.mem_sInf]
      rintro p ⟨le, hp⟩
      by_contra ne
      rw [hp.mul_mem_iff_mem_or_mem, not_or] at ne
      obtain ⟨i, hi⟩ := R.affine.out (Ideal.mem_map_of_mem _ irr)
      refine l (.of p fun r => hp.mul_notMem (mt (hp.mem_of_pow_mem i) ne.1) ne.2 (r ?_)) (mt (core_le ·) ne.1) (le_core.2 le)
      exact Ideal.mul_mem_mul (map_pow (R.Q.fst _).ring _ i ▸ Ideal.mem_map_of_mem _ hi) (coord_mem_irr j)
    obtain ⟨N, m⟩ := J.radical.mul_mem_left ((R.toBase n).ring (G.bot z).val) this
    refine ⟨(c * G.top z j) ^ N, mt (z.1.isPrime.mem_of_pow_mem _) (z.1.isPrime.mul_notMem hc hj), _, m, fun m => ?_⟩
    have : h.ρ G ((R.toBase n).ring (G.bot z).val * ((R.toBase n).ring c.val * (coord R.Q j).val)) = algebraMap _ _ (c * G.top z j).val :=
      LinearMap.ext fun m => by
        rw [mul_left_comm, Module.algebraMap_end_apply]
        simp only [map_mul, Module.End.mul_apply, ρ_base, ρ_coord, Form.val_mul, mul_smul]
    rw [map_pow, this, ← map_pow]
    rfl

theorem scalar_spread : Scalar K (h.spread G) := show Scalar K (h.action G).sheaf from fun b c => of_ext M fun m => by
  rw [h.of_act G (by simpa using SetLike.algebraMap_mem_graded (R.stage n).deg c), ← (R.toBase n).alg.commutes, Map.alg_apply, ρ_base,
    M.smul_of _ (SetLike.algebraMap_mem_graded _ c) (zero_add _), h.scalar]

theorem onRoots (i) : OnRoots (R.lines n i) (.X - .C (a i)) (h.spread G) := show OnRoots _ _ (h.action G).sheaf from fun b => by
  have mem (σ) : (R.lines n i).val σ ∈ (R.stage n).deg (b + (R.lines n i).deg - b) := by rw [add_sub_cancel_left]; exact System.mem ..
  refine ⟨isIso_act (mem 0) ?_, algebraMap K _ (a i), of_ext M fun m => ?_, by simp⟩
  · have := (h.lies G).bijective_lines ⟨_, MvPolynomial.X (i, 0), MvPolynomial.isWeightedHomogeneous_X k _ _⟩ (MvPolynomial.X_ne_zero _)
    rwa [MvPolynomial.aeval_X] at this
  · rw [Functor.map_comp, ModuleCat.comp_apply, h.of_act G (mem 0), h.of_act G (mem 1), ρ_zero, ρ_one, map_smul, scal_of']
    rfl

end OnFibre

end

end RamanujanBound.Average.Roots
