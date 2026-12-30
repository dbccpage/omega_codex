import Gln.GaussianModel.SteinbergForms.Variety.Faithful
import Gln.GaussianModel.SteinbergForms.Variety.Copies.Ultraproducts
import Gln.GaussianModel.SteinbergForms.Variety.Extension.GenericPoints

namespace SteinbergForms
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology SteinbergForms.Frame

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : DimGroup} {P I : Type} [MulAction G P] {𝒰 : Ultrafilter I} {T U : Frame Ω G P}

theorem Frame.IsCopy.of_udiag (h : (T.map (udiag 𝒰 Ω)).IsCopy (U.map (udiag 𝒰 Ω))) : T.IsCopy U := by
  have w : U.width = T.width := h.width
  refine ⟨w, fun n x ψ δ p => ?_⟩
  let E : Fin n ⊕ Bool → Key G P := Sum.elim (fun i => .K (x i) (ψ i)) (cond · .space .zero)
  have t := T.rk_pos
  obtain ⟨Z, Q, Q', Θ, -, d, q, q', -, ne, u, -, near⟩ := h.exists_iso E (δ := δ / 200 * rk T.space) (by positivity) Set.countable_empty
  simp only [map_sites, map_unit, map_term, Set.union_empty, Set.disjoint_union_left, ← Copying.rk_pos] at d u near ne
  obtain ⟨Q, _, o, rfl⟩ := exists_ultralimit_on q
  obtain ⟨Q', _, o', rfl⟩ := exists_ultralimit_on q'
  obtain ⟨Θ, _, rfl⟩ := exists_ultralimit_eq Θ
  have r := tendsto_rk_ultralimit 𝒰 Q; have r' := tendsto_rk_ultralimit 𝒰 Q'
  have e := (r.const_mul (rk T.space)).const_mul (δ / 100)
  have pos := mul_pos p (mul_pos t ne.1)
  have a (k) : ∀ᶠ i in 𝒰, dist ((Θ i).relImage (T.term (E k) ⊓ Q i)) (U.term (E k) ⊓ Q' i) < δ / 100 * (rk T.space * rk (Q i)) := by
    obtain ⟨_, x⟩ := ultralimit_natural₂ 𝒰 Θ (fun i => T.term (E k) ⊓ Q i) relImage (by simp)
    refine (tendsto_dist_ultralimit 𝒰 _ _).eventually_lt e ?_
    simp only [x, ultralimit_inf, ulim_const_eq_ultrapowerDiagonal]; linarith [near k]
  have b := ((r.const_mul (rk T.space)).sub (r'.const_mul (rk U.space))).abs.eventually_lt e <| by
    rw [sub_eq_zero.2 (by rw [T.rk_space, U.rk_space, w]; linear_combination G.vol T.width * u), abs_zero]; linarith
  obtain ⟨i, a, b, c, c'⟩ := ((eventually_all.2 a).and (b.and ((r.eventually_const_lt ne.1).and (r'.eventually_const_lt ne.2)))).exists
  have f (k) := On.indep (T.on_term k) (o i) d.1; have f' (k) := On.indep (U.on_term k) (o' i) d.2
  have s : rk (T.space ⊓ Q i) = rk T.space * _ := (f .space).rk_inf
  have s' : rk (U.space ⊓ Q' i) = rk U.space * _ := (f' .space).rk_inf
  rw [← s] at a b; rw [← s'] at b
  exact ((NearIso.of_sends (δ := δ / 100) (X := fun k => T.term (E k)) (X' := fun k => U.term (E k)) rich_top (.inr false) (.inr true)
    ⟨Θ i, trivial, fun k => (a k).le⟩ (by simp) (fun _ => ⟨T.term_le _, f _, by simp⟩) (fun _ => ⟨U.term_le _, f' _, by simp⟩) ⟨rfl, rfl⟩
    (Copying.rk_pos.1 ((mul_pos t c).trans_eq s.symm)) (Copying.rk_pos.1 ((mul_pos U.rk_pos c').trans_eq s'.symm)) (by positivity) b.le).comp
      Sum.inl).mono (by linarith)

theorem Variety.exists_faithful (S : Variety Ω G P) : ∃ (Ω' : Lin) (_ : Tensor Ω') (_ : Complete Ω') (_ : IsRich Ω') (P' : Type) (_ : MulAction G P')
    (S' : Variety Ω' G P') (e : S.Ext S') (v : S'.Var), e.Faithful v ∧ v.frames = S'.frames ∧
      ∀ {H : DimGroup} {Q : Type} [MulAction H Q] {U U' : Frame Ω H Q}, (U.map e.emb).IsCopy (U'.map e.emb) → U.IsCopy U' := by
  obtain ⟨𝒰, u⟩ := Ultrafilter.exists_le S.generic
  obtain ⟨S', e, emb, -, fr, K⟩ := S.exists_ultrapower₃ 𝒰
  refine ⟨_, _, _, inferInstance, _, _, S', e, ⟨e.ground S.ground, id, Ground.generic_iff.2 ?_⟩, ⟨rfl, fr, fun h => .of_udiag (emb ▸ h)⟩, fr.symm,
    fun h => .of_udiag (emb ▸ h)⟩
  rintro k U ψ _ f ⟨X, -, rfl⟩ y
  choose T m r using fun i => (f i).1
  obtain rfl := funext r
  have lim (T : Frame Ω G P) (x : P → P) (ψ) : HasLim fun i => T.K (x i) ψ := .of_on T.countable fun _ => T.on_K ..
  have t (y : P → P) : Tendsto (fun x => exc (block T ψ (y x)) X) 𝒰 (𝓝 (exc (block (fun i => e.frame (T i)) ψ y) (e.emb X))) := by
    simpa [emb, block, K] using tendsto_exc_ultralimit 𝒰 (fun x => pi fun i => (T i).K (y x) (ψ i)) fun _ => X
  refine le_of_forall_pos_le_add fun ε p => le_of_tendsto_of_tendsto (t y) ((t _).add_const ε) (u ?_)
  exact mem_iInf_of_mem k <| mem_iInf_of_mem T <| mem_iInf_of_mem ψ <| mem_iInf_of_mem (fun i => (e.fits_iff (m i)).1 (f i).2) <|
    mem_iInf_of_mem X <| mem_iInf_of_mem ε <| mem_iInf_of_mem p fun _ h => h _

end SteinbergForms
