import Gln.GaussianModel.SteinbergRankThree.Descent.AlgebraicClasses.Ultrapower.ConstantExtension
import Gln.GaussianModel.SteinbergRankThree.Descent.AlgebraicClasses.Ultrapower.SemicontinuityWitness
import Gln.GaussianModel.MaassForms.RichFields.UltraproductRepresentatives

namespace SteinbergRankThree.Descent.Ultra
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Hodge Variety Base Riemann

variable {G : HaarGroup} {A : Base G} {B C : A.Over} {I : Type} {𝒰 : Ultrafilter I} {K : B.Ω.Sub Unit} {M Z : Sys B.Ω} {X Y S L : I → Sys B.Ω}
  {X' Y' S' L' : Sys (B.upow 𝒰).Ω} {Λ c : ℝ} {ζ : C.SurfaceClass}

theorem field_const (X : A.k.Sub Unit) : A.v.field (A.const X) := A.v.const_le (const_mem X)

theorem excess_fn_emb_const (f : B.Hom C) (k : B.v.field K) (D) : exc (f.fn.emb K) (C.const (f.emb D)) = exc K (B.const D) :=
  f.fn_const D ▸ f.fn.emb.exc_apply_apply k (field_const D)

theorem sys_normal (f : B.Hom C) (k : B.v.field K) (N D) :
    f.sys (sys (B.const N) (K ⊔ B.const D)) = sys (C.const (f.emb N)) (f.fn.emb K ⊔ C.const (f.emb D)) := by
  rw [← f.fn_const, ← f.fn_const, ← f.fn.emb.map_sup k (field_const D)]
  exact Sys.map_sys _ (field_const N) (Class.sup _ k (field_const D))

theorem ultrapower_comp_diag (f : B.Hom C) : (f.upow 𝒰).comp (B.diag 𝒰) = (C.diag 𝒰).comp f := Over.Hom.ext (by simp)

variable (𝒰) in
theorem tendsto_excess_const_ultralimit (k : B.v.field K) (D : I → B.k.Sub Unit) [HasLim D] :
    Tendsto (fun i => exc K (B.const (D i))) 𝒰 (𝓝 (exc ((B.diag 𝒰).fn.emb K) ((B.upow 𝒰).const (ulim 𝒰 D)))) := Metric.tendsto_nhds.2 fun ε e => by
  obtain ⟨U, c, o⟩ := HasLim.exists_on D
  have e3 : 0 < ε / 3 := by positivity
  obtain ⟨E, h⟩ := exists_imitation (B.diag 𝒰) k c e3
  filter_upwards [Metric.tendsto_nhds.1 (tendsto_exc_ultralimit 𝒰 (fun _ => E) D) _ e3] with i near
  have a := h _ ((B.diag 𝒰).emb.on (o i))
  have b := h (ulim 𝒰 D) (on_ultralimit (.of_forall o))
  rw [excess_fn_emb_const _ k, (B.diag 𝒰).emb.excess_hom_eq] at a
  rw [ulim_const_eq_ultrapowerDiagonal] at near
  simp only [Real.dist_eq, abs_lt, abs_le] at a b near ⊢
  constructor <;> linarith [a.1, a.2, b.1, b.2, near.1, near.2]

variable (𝒰) in
theorem tendsto_excess₂ (k : B.v.field K) (N D : I → B.k.Sub Unit) [HasLim N] [HasLim D] : Tendsto (fun i => exc (B.const (N i)) (K ⊔ B.const (D i))) 𝒰
    (𝓝 (exc ((B.upow 𝒰).const (ulim 𝒰 N)) ((B.diag 𝒰).fn.emb K ⊔ (B.upow 𝒰).const (ulim 𝒰 D)))) := by
  have (A : Base G) (K) (N D : A.k.Sub Unit) : exc (A.const N) (K ⊔ A.const D) = exc K (A.const (N ⊔ D)) + exc N D - exc K (A.const D) := by
    rw [← A.const.excess_hom_eq (X := N), A.const.map_sup]; simp only [exc, sup_left_comm K]; ring
  rw [funext fun i => this .., this, ← ultralimit_sup]
  exact ((tendsto_excess_const_ultralimit 𝒰 k _).add (tendsto_exc_ultralimit 𝒰 N D)).sub (tendsto_excess_const_ultralimit 𝒰 k D)

variable (𝒰) in
def IsLim (X : I → Sys B.Ω) (X' : Sys (B.upow 𝒰).Ω) : Prop := ∃ (K : _) (N D : I → B.k.Sub Unit), B.v.field K ∧ HasLim N ∧ HasLim D ∧
  (fun i => sys (B.const (N i)) (K ⊔ B.const (D i))) = X ∧
    sys ((B.upow 𝒰).const (ulim 𝒰 N)) ((B.diag 𝒰).fn.emb K ⊔ (B.upow 𝒰).const (ulim 𝒰 D)) = X'

theorem isLim_fixed (o : M.Over B.v.const B.v.field) : IsLim 𝒰 (fun _ => M) ((B.diag 𝒰).sys M) := by
  obtain ⟨N, e⟩ := exists_const o.source
  have : sys (B.const N) (M.kernel ⊔ B.const ⊥) = M := by simp [e]
  exact ⟨_, fun _ => N, fun _ => ⊥, o.kernel, inferInstance, inferInstance, funext fun _ => this, by
    rw [ulim_const_eq_ultrapowerDiagonal, ulim_const_eq_ultrapowerDiagonal, ← sys_normal (B.diag 𝒰) o.kernel, this]⟩

theorem exists_isLim (o : X'.Over (B.upow 𝒰).v.const (B.upow 𝒰).v.const) : ∃ X, IsLim 𝒰 X X' ∧ ∀ᶠ i in 𝒰, (X i).Over B.v.const B.v.const := by
  obtain ⟨N, D, rfl⟩ := X'.exists_rep
  obtain ⟨n, d, p⟩ := Sys.over_sys.1 o
  obtain ⟨N, rfl⟩ := exists_const n
  obtain ⟨D, rfl⟩ := exists_const d
  obtain ⟨N, a, rfl⟩ := exists_ultralimit_eq N
  obtain ⟨D, b, rfl⟩ := exists_ultralimit_eq D
  exact ⟨_, ⟨⊥, N, D, B.v.field.bot, a, b, rfl, by simp⟩,
    ((tendsto_exc_ultralimit 𝒰 N D).eventually_const_lt (u := 0) (by simpa using p)).mono fun i p => by simpa [const_mem]⟩

namespace IsLim
variable (h : IsLim 𝒰 X X')
include h

theorem map (f : B.Hom C) : IsLim 𝒰 (fun i => f.sys (X i)) ((f.upow 𝒰).sys X') := by
  obtain ⟨K, N, D, k, _, _, rfl, rfl⟩ := h
  refine ⟨_, _, _, f.fn.field k, inferInstance, inferInstance, funext fun i => (sys_normal f k (N i) (D i)).symm, ?_⟩
  rw [sys_normal _ ((B.diag 𝒰).fn.field k), ← Over.Hom.fn_comp _ _ k, ← Over.Hom.fn_comp _ _ k, ultrapower_comp_diag, Over.Hom.upow_emb, SitedFieldEmbedding.uprod_ultralimit,
    SitedFieldEmbedding.uprod_ultralimit]

theorem mul (h' : IsLim 𝒰 Y Y') : IsLim 𝒰 (X * Y) (X' * Y') := by
  obtain ⟨K, N, D, k, _, _, rfl, rfl⟩ := h
  obtain ⟨K', N', D', k', _, _, rfl, rfl⟩ := h'
  have sites (K : B.Ω.Sub Unit) (N D : I → B.k.Sub Unit) [HasLim N] [HasLim D] : ∃ U : Set Site, U.Countable ∧ On U K ∧ (∀ i, On U (N i)) ∧ ∀ i, On U (D i) :=
    have ⟨_, a, k⟩ := exists_on K
    have ⟨_, b, n⟩ := HasLim.exists_on N
    have ⟨_, c, d⟩ := HasLim.exists_on D
    ⟨_, a.union (b.union c), On.inl k, fun i => On.inr (On.inl (n i)), fun i => On.inr (On.inr (d i))⟩
  obtain ⟨U, c, a, n, d⟩ := sites K N D
  obtain ⟨U', c', a', n', d'⟩ := sites K' N' D'
  obtain ⟨g, off⟩ := Site.exists_disjoint c' c
  replace off := off.subset_compl_left
  have (A : Base G) {K K' N N' D D'} (a : On U K) (n : On U N) (d : On U D) (a' : On U' K') (n' : On U' N') (d' : On U' D') :
      sys (A.const (N ⊓ perm g N')) (K ⊔ perm g K' ⊔ A.const (D ⊔ perm g D')) = sys (A.const N) (K ⊔ A.const D) * sys (A.const N') (K' ⊔ A.const D') := by
    rw [← sys_perm g (A.const N'), sys_mul (A.const.on n) (Class.sup _ a (A.const.on d)) (On.mono (On.image (A.const.on n') g) off)
      (On.mono (On.image (Class.sup _ a' (A.const.on d')) g) off)]
    simp [sup_sup_sup_comm]
  refine ⟨_, _, _, Class.sup _ k (B.v.field.perm_mem g k'), inferInstance, inferInstance, funext fun i => this _ a (n i) (d i) a' (n' i) (d' i), ?_⟩
  rw [ultralimit_inf, ultralimit_sup, ultralimit_perm, ultralimit_perm, (B.diag 𝒰).fn.emb.map_sup k (B.v.field.perm_mem g k'), (B.diag 𝒰).fn.emb.map_perm g k']
  exact this _ (PartialFieldEmb.on _ k a) (on_ultralimit (.of_forall n)) (on_ultralimit (.of_forall d)) (PartialFieldEmb.on _ k' a') (on_ultralimit (.of_forall n')) (on_ultralimit (.of_forall d'))

theorem pow : ∀ m : ℕ, IsLim 𝒰 (X ^ m) (X' ^ m)
  | 0 => by simpa [Over.Hom.sys, Pi.one_def] using isLim_fixed (𝒰 := 𝒰) (B := B) .one
  | m + 1 => by simpa only [pow_succ] using (pow m).mul h

theorem splits (s : Splits (B.upow 𝒰).v.const X' S' L') : ∃ S L, IsLim 𝒰 S S' ∧ IsLim 𝒰 L L' ∧ ∀ i, Splits B.v.const (X i) (S i) (L i) := by
  obtain ⟨K, N, D, k, n, d, rfl, rfl⟩ := h
  obtain ⟨N', A', C', c, l, e, rfl, rfl⟩ := s
  obtain ⟨g, en, ea⟩ := sys_eq_iff.1 e
  obtain ⟨E, ec⟩ := exists_const (SubField.perm_mem _ g c)
  obtain ⟨E, c, le, rfl⟩ := exists_ultralimit_le (Y := E) (B := N) (by simpa [en, ← ec] using (perm g).mono l)
  exact ⟨_, _, ⟨K, E, D, k, c, d, rfl, by rw [ec, ← ea, sys_perm]⟩, ⟨K, N, fun i => D i ⊔ E i, k, n, inferInstance, rfl,
    sys_eq_iff.2 ⟨g, en, by simp [ea, ← ec, sup_assoc]⟩ |>.symm⟩, fun i => ⟨_, _, _, const_mem (E i), B.const.mono (le i), rfl, rfl, by simp [sup_assoc]⟩⟩

theorem rank : Tendsto (fun i => (X i).rank) 𝒰 (𝓝 X'.rank) := by
  obtain ⟨K, N, D, k, _, _, rfl, rfl⟩ := h
  simpa only [Sys.rank_sys] using tendsto_excess₂ 𝒰 k N D

theorem le_hull (p : 0 < X'.rank) (l : 0 ≤ Λ) (lt : c < X'.hull (B.upow 𝒰).v.const Λ) : ∀ᶠ i in 𝒰, c ≤ (X i).hull B.v.const Λ := by
  obtain ⟨K, N, D, k, _, _, rfl, rfl⟩ := h
  have m (i) := isMinimiser (const_mem (N i)) l (K ⊔ B.const (D i))
  choose E e using fun i => exists_const (m i).mem
  have : HasLim E :=
    have ⟨_, a, n⟩ := HasLim.exists_on fun i => B.const (N i)
    have ⟨_, b, d⟩ := HasLim.exists_on fun i => K ⊔ B.const (D i)
    .of_on (a.union b) fun i => B.const.on_iff.1 (e i ▸ on_minimiser l (On.inl (n i)) (On.inr (d i)))
  rw [Sys.rank_sys] at p
  grw [Sys.hull_sys, rawHull_le l (const_mem (A := (B.upow 𝒰).toBase) (ulim 𝒰 E)), (B.upow 𝒰).const.excess_hom_eq] at lt
  refine ((((tendsto_exc_ultralimit 𝒰 N E).add ((tendsto_excess₂ 𝒰 k E D).const_mul Λ)).div (tendsto_excess₂ 𝒰 k N D) p.ne').eventually_const_le lt).mono fun i le => ?_
  rwa [Sys.hull_sys, (m i).eq, ← e, B.const.excess_hom_eq]

theorem follows (p : 0 < X'.rank) : Follows 𝒰 (B.diag 𝒰).fn.towerHom X X' := fun _ o m _ l _ =>
  ((isLim_fixed o).mul (h.pow m)).le_hull (by rw [Sys.rank_mul, Sys.rank_pow]; exact mul_pos ((B.diag 𝒰).fn.towerHom.over o).pos (pow_pos p m)) l

theorem le_chern (f : B.Hom C) (z : B.V.Finite Z) (piece : ∀ᶠ i in 𝒰, Piece B.v.const Z (X i)) (n : Nef ζ)
    (lt : c < (f.upow 𝒰).proj ((C.diag 𝒰).cl ζ) ⬝ (B.upow 𝒰).V.chern X') : ∀ᶠ i in 𝒰, c ≤ f.proj ζ ⬝ B.V.chern (X i) := by
  obtain c0 | c0 := le_total c 0
  · exact .of_forall fun i => c0.trans ((f.nef_proj n).dot_nonneg ((nef_cls _).smul (Sys.rank_nonneg _)))
  have x : (B.upow 𝒰).V.Finite X' := not_not.1 fun x => c0.not_gt (by simpa [chern, cls_of_not x] using lt)
  have p := x.over.pos
  have y := (f.upow 𝒰).finite x
  rw [chern, dot_smul, ← div_lt_iff₀' p, Over.Hom.proj_dot, Over.Hom.cl_cls _ x, dot_comm] at lt
  obtain ⟨d, lo, hi⟩ := exists_between lt
  obtain ⟨_, s⟩ := exists_below z (half_pos p)
  obtain ⟨_, t⟩ := exists_below (f.finite z) (half_pos p)
  replace piece := piece.and (h.rank.eventually_const_le (half_lt_self p))
  filter_upwards [(h.rank.mul_const d).eventually_const_le ((div_lt_iff₀' p).1 lo), ((h.map f).follows y.over.pos).le_dot
    (fun η _ => (map_pads (C.diag 𝒰) η).le) y (piece.mono fun i ⟨x, r⟩ => t _ (x.map f.fn.towerHom z)
      (r.trans (Sys.rank_map _ B.V.le (s _ x r).finite.over).ge)) (by simp) n d hi, piece] with i a b ⟨x, r⟩
  rw [chern, dot_smul, f.proj_dot, f.cl_cls (s _ x r).finite]
  exact a.trans (mul_le_mul_of_nonneg_left b (Sys.rank_nonneg _))

end IsLim
end SteinbergRankThree.Descent.Ultra
