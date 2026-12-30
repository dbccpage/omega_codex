import Gln.GaussianModel.SteinbergRankThree.ConstantExtension.Lemmas
import Gln.GaussianModel.SteinbergRankThree.Line.SmallSubfields.Existence

noncomputable section
namespace SteinbergRankThree.Constants.Small
open GaussianFoundations GaussianFoundations.Galois Lin.Sub
variable {L : Lin} {ι κ : Type} [Finite ι] [Finite κ] {T : L.Sub (Unit ⊕ Unit)} {X : L.Sub ι}

theorem mem_turn_equiv {θ : L.M ≃+ L.M} (e : ∀ x, x ∈ T ↔ x (.inr ()) = θ (x (.inl ()))) {y} : y ∈ turn T X ↔ (fun i => θ.symm (y i)) ∈ X := by
  simp [mem_turn, e, ← θ.symm_apply_eq, ← funext_iff]

section
variable [Tensor L] (p : IsPacking T)

def turnEmb : Emb L L where
  toHom := .mk' (turn T)
    (fun X Y => by obtain ⟨θ, e⟩ := exists_addEquiv p (map_fst_eq_top p); ext; simp [mem_turn_equiv e])
    (fun f X => by
      obtain ⟨θ, e⟩ := exists_addEquiv p (map_fst_eq_top p)
      have n x i : f.app (fun i => θ.symm (x i)) i = θ.symm (f.app x i) := Mat.app_natural f θ.symm.toAddMonoidHom x i
      ext y; simp only [mem_turn_equiv e, Lin.Sub.mem_map]; rw [θ.symm.surjective.comp_left.exists]
      simp [Function.comp_def, funext_iff, n])
    fun f X => by
      obtain ⟨θ, e⟩ := exists_addEquiv p (map_fst_eq_top p)
      have n x i : f.app (fun i => θ.symm (x i)) i = θ.symm (f.app x i) := Mat.app_natural f θ.symm.toAddMonoidHom x i
      ext; simp [mem_turn_equiv e, ← n]
  rk_eq := rk_turn p

@[simp] theorem turnEmb_apply (X : L.Sub ι) : turnEmb p X = turn T X := rfl

include p

theorem turn_map (f : Mat ι κ) (X : L.Sub ι) : turn T (X.map f) = (turn T X).map f := (turnEmb p).map_map f X

theorem turn_prod (X : L.Sub ι) (Y : L.Sub κ) : turn T (X.prod Y) = (turn T X).prod (turn T Y) := (turnEmb p).map_prod X Y

end

variable [World L] (p : IsPacking T) (n : Neutral T)
include p n

variable (ι) in
theorem exists_turn_maps : ∃ f g : L.Map ι ι, (∀ D, f.Mor D D ∧ g.Mor D D) ∧ (∀ x, g (f x) = x) ∧ ∀ X, turn T X = f.image X := by
  have := Fintype.ofFinite ι
  have key {T : L.Sub (Unit ⊕ Unit)} (n : Neutral T) (θ : L.M → L.M) (e : ∀ x, x ∈ T ↔ x (.inr ()) = θ (x (.inl ()))) :
      ∃ f : L.Map ι ι, (∀ D, f.Mor D D) ∧ ∀ x, f x = fun i => θ (x i) := by
    classical
    have r (x y : Unit → L.M) : T.Rel x y ↔ (fun i => θ (x i)) = y := (e _).trans (by simp [funext_iff, Unique.forall_iff, eq_comm])
    let a : L.Map Unit Unit := ⟨_, T, r⟩
    have g : a.graph = T := by ext x; rw [← Sum.elim_comp_inl_inr x]; exact Lin.Map.rel_graph.trans (r ..).symm
    have m : a.Mor 0 0 := Lin.Map.mor_zero_iff.2 (g ▸ n)
    obtain ⟨f, hf⟩ : ∃ f : L.Map ι ι, ∀ x, f x = fun i => θ (x i) :=
      ⟨(Lin.Map.ofMat (.pull (·, ()))).comp ((Lin.Map.pi fun _ : ι => a).comp (.ofMat (.pull Prod.fst))), fun _ => by simp; rfl⟩
    refine ⟨f, fun D => ?_, hf⟩
    refine .of_entries (a := fun k i => if k = i then a else 0) (fun k i => ?_) fun x k => ?_
    · split_ifs with h
      exacts [by simpa [h] using m.add_const (D i), .zero]
    · rw [Finset.sum_eq_single_of_mem k (Finset.mem_univ k) fun i _ h => by simp [h.symm], ite_eq_left rfl, hf]; rfl
  obtain ⟨θ, e⟩ := exists_addEquiv p (map_fst_eq_top p)
  obtain ⟨f, a, hf⟩ := key n θ e
  obtain ⟨g, b, hg⟩ := key (Neutral.comap (f := .pull Sum.swap) n) θ.symm fun x => by simp [e, θ.eq_symm_apply, eq_comm]
  refine ⟨f, g, fun D => ⟨a D, b D⟩, by simp [hf, hg], fun X => ?_⟩
  ext; simp [mem_turn, e, hf, funext_iff, eq_comm]

theorem bundle_neutralAut_iff : Bdl (turn T X) ↔ Bdl X := by
  obtain ⟨f, g, m, i, e⟩ := exists_turn_maps ι p n
  refine ⟨fun b => ?_, Bdl.turn n.1⟩
  convert (m 0).2.bundle_image b
  ext; simp [e, i]

theorem deg_turn (D : ι → L.Div) (b : Bdl X) : deg D (turn T X) = deg D X := by
  obtain ⟨f, g, m, i, e⟩ := exists_turn_maps ι p n
  rw [e, (m D).1.deg_image (m D).2 b fun x _ => i x]

theorem ht_turn (b : Bdl X) : ht (turn T X) = ht X := by simpa using deg_turn p n 0 b

theorem neutral_turn_iff : Neutral (turn T X) ↔ Neutral X :=
  ⟨fun h => have b := (bundle_neutralAut_iff p n).1 h.1; ⟨b, (ht_turn p n b).symm.trans h.2⟩, Neutral.turn n⟩

theorem vol_turn (D : ι → L.Div) : ∀ X : L.Sub ι, vol D (turn T X) = vol D X :=
  eq_of_eq_on_bundle₂ (fun X b => by simpa [deg, ht_turn p n b] using deg_turn p n D b) ((Degrees.continuous_vol D).comp (turnEmb p).isometry.continuous)

theorem lenAt_turn (V : L.Div) (f : Mat ι κ) (X : L.Sub ι) : lenAt V f (turn T X) = lenAt V f X := by rw [lenAt, ← turn_map p, vol_turn p n, lenAt]

theorem distAt_turn (V : L.Div) (X Y : L.Sub ι) : distAt V (turn T X) (turn T Y) = distAt V X Y := by
  rw [distAt, ← turn_prod p, lenAt_turn p n, rk_turn p, rk_turn p, distAt]

theorem lenDist_turn (V : L.Div) (X Y : L.Sub ι) : Probe.lenDist V (turn T X) (turn T Y) = Probe.lenDist V X Y := by
  simp only [Probe.lenDist, distAt_turn p n]

end SteinbergRankThree.Constants.Small
