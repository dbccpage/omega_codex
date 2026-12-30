import Gln.GaussianModel.SteinbergForms.Theta.Torus.Basic
import Gln.GaussianModel.SteinbergForms.Theta.OrdinaryConfigurations.AdicEmbedding

noncomputable section
namespace SteinbergForms.Reduction
open Filter Topology GaussianFoundations GaussianFoundations.Galois Maass Abelian Theta
open SteinbergRankThree (Deep AdicAction ordMap)

theorem map_ker_le {L K : Lin} (ξ : Lax L K) {f : L.Map Unit Unit} {g : K.Map Unit Unit} (e : ξ f.graph = g.graph) : ξ f.ker ≤ g.ker := by
  have k {M : Lin} (f : M.Map Unit Unit) : f.ker = f.graph.comap .inl := by ext; simp [Lin.Map.mem_graph, Pi.zero_def]
  rw [k, k, ← e]; exact ξ.comap_le ..

theorem eq_one_of_graph {L K : Lin} (ξ : Lax L K) {g : K.Map Unit Unit} (e : ξ (1 : L.Map Unit Unit).graph = g.graph) : g = 1 := Lin.Map.ext fun x => by
  have k : (1 : L.Map Unit Unit).graph ≤ Lin.Sub.comap (.fst - .snd) ⊥ := fun x => by simp +contextual [sub_eq_zero, Lin.Map.mem_graph]
  have := e ▸ ξ.le_comap k
  symm; simpa [sub_eq_zero] using @this (Sum.elim x (g x)) (Lin.Map.mem_graph.2 rfl)

variable {V ι : Type} [AddCommGroup V] [Module ℚ V] [Fintype ι] {A : Torus V ι} {τ : Scale} {w : ℝ} (𝒱 : Ultrafilter ℕ)

theorem tendsto_outer : Tendsto (fun i : τ.outer 𝒱 => i.2) (τ.outer 𝒱).𝒰 τ.𝒰 := fun _ h => Scale.eventually_outer.2 (.of_forall fun _ => h)

def outerBasis {y : Polarised A} (b : y.Basis τ w) : y.Basis (τ.outer 𝒱) w where
  dim i := b.dim i.2
  cls i := b.cls i.2
  sec i := b.sec i.2
  tendsto_cls := b.tendsto_cls.comp (tendsto_outer 𝒱)
  tendsto_dim := b.tendsto_dim.comp (tendsto_outer 𝒱)
  monomials := let ⟨s, C, f, a, h⟩ := b.monomials; ⟨s, C, f, a, (tendsto_outer 𝒱).eventually h⟩
  indep := (tendsto_outer 𝒱).eventually b.indep

variable {𝒱} [SteinbergRankThree.Datum] {L K : Lin} [World L] {W : AllFields τ L} [Tensor K] [AdicAction (τ.outer 𝒱) K] (D : Deep W 𝒱 K)

def deepPoint : Galois.Point L K := D.hat.comp (udiag 𝒱 L).toPoint

theorem deepPoint_graph {F : Type} [Field F] [NumberField F] (j : F →+* Qbar) {κ : τ → Type} (R : Chart κ) {a : ∀ i, Matrix (κ i) (κ i) F} (h : Adic.Admissible a) :
    deepPoint D ((W.wide j).act (R.kernel a)).graph = (ordMap K (outerChart 𝒱 R) fun i => (a i.2).map (D.num.comp j)).graph :=
  (congrArg (D.hat ·) (ulim_const_eq_ultrapowerDiagonal ..).symm).trans (D.hat_act j (outerChart 𝒱 R) (a ·.2) (fun _ => h) (ordinary_outer 𝒱 (ordinary_map (D.num.comp j) h)).1)

include D in
theorem full_outer {κ : τ → Type} [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)] {R : Chart κ} (f : IsFull W R) : Full K (outerChart 𝒱 R) := by
  have := deepPoint_graph D (Rat.castHom _) R .one
  simp only [Matrix.map_one _ (map_zero _) (map_one (D.num.comp (Rat.castHom _)))] at this
  exact ⟨f.poly.imp fun _ => (tendsto_outer 𝒱).eventually, eq_one_of_graph (deepPoint D).toLax (by rw [← f]; exact this)⟩

theorem point_family [Complete K] [HasAdic W] [Nonempty ι] [A.Algebraic] (y : Polarised A) (γ) (h : 0 < w) :
    ((y.family W γ w).point (deepPoint D)).Equiv (y.adic K (D.num.comp γ) w) := by
  obtain ⟨b, R, f, e⟩ := y.exists_family_eq W h
  have q := full_outer D f
  refine e γ ▸ .trans (Config.equiv_of_ker (funext fun a => eq_of_le_of_rk_le ?_ ?_)) ((outerBasis 𝒱 b).adic_equiv h (Q := outerChart 𝒱 R) q _)
  · obtain ⟨_, ⟨F, _, _, j, m, k, u⟩, v⟩ := b.low a
    obtain ⟨m', k', u', r⟩ := (outerBasis 𝒱 b).monomials.exists_rows y a
    replace v : ∀ᶠ i in τ.𝒰, b.ker a i = LinearMap.ker ((m i).map j).mulVecLin := (u.and v).mono fun _ h => h.1 ▸ h.2
    have o : Adm (τ := τ.outer 𝒱) fun i => (m i.2).map j := adm_map j (k.imp fun _ => (tendsto_outer 𝒱).eventually)
    rw [Config.point_ker, Config.ofSubspaces_ker, f.admissibleCommonKer_eq j k v]
    exact (map_ker_le _ (deepPoint_graph D _ R k)).trans <| (q.rowKer_square (o.ordinary (D.num.comp γ))).ge.trans <|
      (o.rowKer_le q _ (k'.isRows _) ((((tendsto_outer 𝒱).eventually v).and u').mono fun _ h => h.1.ge.trans h.2.le)).trans (r _ q).ge
  exact (tendsto_nhds_unique ((outerBasis 𝒱 b).monomials.tendsto_rk y _ q a) ((f.tendsto_rk (γ := γ) (b.low a)).comp (tendsto_outer 𝒱))).le.trans ((deepPoint D).rk_eq _).ge

end SteinbergForms.Reduction
