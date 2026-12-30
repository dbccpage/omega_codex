import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Towers.Square

noncomputable section

namespace FormsAsCovers.Blur.True
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Maass Grand Grand.Variety Filter Topology
open Grand.Volume (tail)
open scoped Pointwise Grand.Volume

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] {𝓖 : Setting L n} {𝔾 : Subgroup (GL (Fin n) 𝔸)} {V : Submodule ℚ (Grand.Test (Fin n) ℝ)}
  {stable : ∀ (g : 𝔾) (v : V), g.1 • v.1 ∈ V} {A : Set (Op (Sht (matrices L) n))} {M : HodgeModel (ground 𝓖) 𝓖 𝔾 V stable A}

local notation "𝔽" => Op (Sht (matrices L) n)

def HodgeSquare.IsGenerated (Q : HodgeSquare M) : Prop := ∃ (_ : Consts (Op (ground 𝓖).k.lin) (Op (Dense.SquareField L n))) (_ : Consts (Op (Dense.SquareField L n)) Q.F) (w : AddChar (V × V) Q.F),
  IsCone (Op (ground 𝓖).k.lin) (Op (Dense.SquareField L n)) w ∧
  ((∀ a, Q.y (Variety.emb 𝔽 _ a) = Variety.emb _ Q.F (OpHom.ofFEmb (Dense.SquareField.fst L n) a)) ∧ ∀ v, Q.y (M.x v) = w (v, 0)) ∧
    (∀ a, Variety.emb M.X.F Q.F (Variety.emb 𝔽 _ a) = Variety.emb _ Q.F (OpHom.ofFEmb (Dense.SquareField.snd L n) a)) ∧ ∀ v, Variety.emb M.X.F Q.F (M.x v) = w (0, v)

variable (M) in
open Blur.Dense Blur.Dense.SquareField OpHom in
set_option maxHeartbeats 1600000 in
theorem exists_isGenerated (le : 𝔾 ≤ special n) : ∃ Q : HodgeSquare M, Q.IsGenerated := by
  have := M.countable
  let _ := algebraAlong ℚ (Variety.emb (Sht.Ground L n) 𝔽)
  let _ := algebraAlong ℚ (ofFEmb (snd L n))
  let _ : Consts (Op (ground 𝓖).k.lin) (Op (SquareField L n)) := ⟨(ofFEmb (snd L n)).comp (Variety.emb _ 𝔽)⟩
  have : Serves (Op (ground 𝓖).k.lin) (Op (SquareField L n)) := serves_sq
  obtain ⟨C⟩ := nonempty_cone (Op (ground 𝓖).k.lin) (Op (SquareField L n)) (V × V)
  let Over (y : M.X.F →ₒ C.G) (σ : SitedFieldEmbedding (Sht (matrices L) n) (SquareField L n)) (f : V → V × V) :=
    (∀ a, y (Variety.emb 𝔽 _ a) = Variety.emb _ C.G (ofFEmb σ a)) ∧ ∀ v, y (M.x v) = C.x (f v)
  obtain ⟨y, hy⟩ : ∃ y, Over y (fst L n) (·, 0) := M.cone.exists_hom (C.out.isFree.comp (ofFEmb (fst L n)) (f := .inl V V) (Prod.mk_left_injective 0))
  obtain ⟨x, hx⟩ : ∃ x, Over x (snd L n) (0, ·) := M.cone.exists_hom (C.out.isFree.comp (ofFEmb (snd L n)) (f := .inr V V) (Prod.mk_right_injective 0))
  have lift {y' x' σ σ'} (s : Dense.IsSquare σ σ') (f : V × V →+ V × V) (inj : Function.Injective f) (a : Over y' σ fun v => f (v, 0)) (b : Over x' σ' fun v => f (0, v)) :
      ∃ φ : C.G →ₒ C.G, (∀ s, φ (y s) = y' s) ∧ ∀ s, φ (x s) = x' s := by
    obtain ⟨τ, rfl, rfl⟩ := SquareField.exists_lift s
    obtain ⟨φ, e, k⟩ := C.out.exists_hom (C.out.isFree.comp (ofFEmb τ) inj)
    have one {y y' σ g} (h : Over y σ g) (h' : Over y' (τ.comp σ) fun v => f (g v)) : φ.comp y = y' :=
      M.cone.ext (fun a => by simp only [OpHom.comp_apply, h.1, h'.1, e, ofFEmb_comp]) fun v => by rw [OpHom.comp_apply, h.2, h'.2, k]; rfl
    exact ⟨φ, fun s => DFunLike.congr_fun (one hy a) s, fun s => DFunLike.congr_fun (one hx b) s⟩
  have comp {y σ f} (h : Over y σ f) {γ : M.X.F →ₒ M.X.F} {τ} {g : V → V} (a : ∀ a, γ (Variety.emb 𝔽 _ a) = Variety.emb 𝔽 _ (ofFEmb τ a)) (b : ∀ v, γ (M.x v) = M.x (g v)) :
      Over (y.comp γ) (σ.comp τ) fun v => f (g v) := ⟨fun s => by simp only [OpHom.comp_apply, a, h.1, ofFEmb_comp], fun v => by rw [OpHom.comp_apply, b, h.2]⟩
  have xe (a) : x (Variety.emb (Op (ground 𝓖).k.lin) _ a) = Variety.emb (Op (ground 𝓖).k.lin) C.G a := by rw [← M.adjoins.tower, hx.1, ← C.out.adjoins.tower]; rfl
  have ye (a) : y (Variety.emb (Op (ground 𝓖).k.lin) _ a) = Variety.emb (Op (ground 𝓖).k.lin) C.G a := by
    rw [← xe, ← M.adjoins.tower, hx.1, hy.1]
    exact congrArg _ (Op.graph_inj.1 (by simpa only [graph_ofFEmb] using SquareField.isSquare.same ((Volume.const_iff (ground 𝓖).k).2 ⟨a, rfl⟩)))
  let _ : Consts M.X.F C.G := ⟨x⟩
  refine ⟨⟨C.G, y, isSquare_of ye xe fun Λ p z c => ?_, fun {φ ψ} a (b : ∀ s, φ (x s) = ψ (x s)) => C.out.ext (fun s => ?_) fun v => ?_,
    lift SquareField.isSquare.symm (AddEquiv.prodComm : V × V ≃+ V × V) Prod.swap_injective hx hy, fun ⟨g, g'⟩ => ?_, fun c => ?_⟩, inferInstance, C.consts', C.x, C.out, hy, hx⟩
  · obtain ⟨b, norm, lim⟩ := M.cone.exists_values C.out hy.1 hx.1 (π := .fst V V) (π' := .snd V V) (fun _ _ => Prod.ext) (fun v => ⟨_, hy.2 v, rfl, rfl⟩) (fun v => ⟨_, hx.2 v, rfl, rfl⟩) c
    obtain ⟨Z, best, fix⟩ := exists_fixed_best (ground 𝓖).k (x.comp (Variety.emb 𝔽 _)) (y z) p.le
    obtain ⟨a, e⟩ := Volume.exists_range (ground 𝓖).k (N := Z) <| legFunctions_iff.2 fun γ => fix _ fun c => by
      obtain ⟨ψ, a, b⟩ := M.cone.exists_hom (M.cone.isFree.comp (ofFEmb (Sht.act _ (resGL n (RamanujanBound.Cusp.global γ)))) (f := .id V) Function.injective_id)
      have same (γ) : SameFibre (L := L) (.id _) (Sht.act _ (resGL n (RamanujanBound.Cusp.global γ))) := fun _ _ _ m => (legFunctions_iff.1 m γ).symm
      obtain ⟨φ, i, j⟩ := lift (SquareField.isSquare.comp (τ := .id _) rfl (by ext; simp) (same γ) (same γ⁻¹) fun m => ⟨m, m⟩) (.id _) Function.injective_id hy (comp hx a b)
      rw [← norm_hom φ.toRingHom (y z * x.comp _ c)]
      exact congrArg _ (.symm ((map_mul φ ..).trans (congrArg₂ _ (i z) ((j _).trans (congrArg x (a c))))))
    refine ge_of_tendsto' ((norm.const_sub 1).add ((lim z).const_mul Λ)) fun i => (tail_single_le p z a).trans (le_of_eq_of_le ?_ (best _ (b i) e))
    rw [OpHom.comp_apply, M.adjoins.tower, xe, ← ye, ← map_mul]; simp [-map_mul]
  · have ext (φ : C.G →ₒ C.G) := OpHom.ofFEmb_bijective.2 ((toOp C.G).comp (φ.comp (Variety.emb (Op (SquareField L n)) C.G)))
    choose f e using ext
    have one {y σ g} (h : Over y σ g) (a : ∀ s, φ (y s) = ψ (y s)) : (f φ).comp σ = (f ψ).comp σ :=
      ofFEmb_bijective.1 (OpHom.ext fun s => by simp only [ofFEmb_comp, e, OpHom.comp_apply, ← h.1, a])
    exact (toOp C.G).injective (DFunLike.congr_fun ((e φ).symm.trans ((congrArg ofFEmb (SquareField.hom_ext (one hy a) (one hx b))).trans (e ψ))) s)
  · rw [← v.fst_add_snd, C.x.map_add_eq_mul, ← hy.2, ← hx.2, map_mul, map_mul, a, b]
  · let τ (g : 𝔾) : V →+ V := .mk' (fun v => ⟨_, stable g v⟩) fun _ _ => Subtype.ext (smul_add ..)
    have inj (g) : Function.Injective (τ g) := fun _ _ e => Subtype.ext (MulAction.injective g.1 (congrArg Subtype.val e))
    obtain ⟨h, d, e⟩ := le g.2; obtain ⟨h', d', e'⟩ := le g'.2
    exact lift (e ▸ e' ▸ SquareField.isSquare.act (Eq.trans d (.symm d'))) ((τ g).prodMap (τ g')) ((inj g).prodMap (inj g'))
      (by simpa only [AddMonoidHom.coe_prodMap, Prod.map_apply, map_zero] using! comp hy (M.hom_emb g) (M.hom_x g))
      (by simpa only [AddMonoidHom.coe_prodMap, Prod.map_apply, map_zero] using! comp hx (M.hom_emb g') (M.hom_x g'))
      (y' := y.comp (M.acts.hom g)) (x' := x.comp (M.acts.hom g')) (σ := (fst L n).comp (Sht.act _ g.1)) (σ' := (snd L n).comp (Sht.act _ g'.1))
  exact lift (y' := y.comp (M.root c)) (x' := x.comp (M.root c)) (SquareField.isSquare.flow (Real.log (c.1⁻¹ : ℚ))) (DistribSMul.toAddMonoidHom _ c.1⁻¹) (smul_right_injective _ (inv_ne_zero c.2.ne'))
    (by simpa only [DistribSMul.toAddMonoidHom_apply, Prod.smul_mk, smul_zero] using! comp hy (M.root_emb c) (M.root_x c))
    (by simpa only [DistribSMul.toAddMonoidHom_apply, Prod.smul_mk, smul_zero] using! comp hx (M.root_emb c) (M.root_x c))

end FormsAsCovers.Blur.True
