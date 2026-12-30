import Gln.GaussianModel.RankTwo.MainComponent.ConservationLaw.Defs
import Gln.GaussianModel.RankTwo.SecondReduction.Orbits.LargePrime.Line
import Gln.GaussianModel.RankTwo.Points.Grid.Action.Main

noncomputable section
namespace RankTwoForms.Component.JetRanks
open GaussianFoundations GaussianFoundations.Galois Maass Planes ValuedField Filter Topology Points Points.Grid Grid.Action
open Module (End)
open GaussianFoundations.Motives (Qbar)
open scoped Kronecker

variable {τ : Scale} {L : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L} {F : Far W} [Countable F.I]

section
variable {V V' : F.I × τ → Type} [∀ j, AddCommGroup (V j)] [∀ j, Module (LocalRingAtPrime (F.p j.1)) (V j)] [∀ j, AddCommGroup (V' j)] [∀ j, Module (LocalRingAtPrime (F.p j.1)) (V' j)]
  {S S' : Set Site} (X : Action.Model F V S) (Y : Action.Model F V' S')

theorem graph_hom {a} {b : ∀ i, _} (h : ∀ᶠ i in F.𝒰, Entries Adm (b i) ∧ ∀ n, X.mat i n a = b i n) :
    (X.hom a).graph = F.limit.lim fun i => ((X.frame i).act (b i)).graph := by
  classical
  let c (j : F.I × τ) := if Entries Adm fun n => X.mat j.1 n a then a j else 0
  have m (i n) : X.mat i n c = if Entries Adm fun n => X.mat i n a then X.mat i n a else 0 := by
    split_ifs with h <;> rw [Action.Model.mat_apply, Action.Model.coords] <;> simp only [c, h] <;> first | rfl | simp
  have s : X.Small c := fun i => by simp only [m]; split_ifs with h; exacts [h, .zero]
  rw [X.hom_congr (b := c) (h.mono fun i h => univ_mem' (f := (τ.𝒰 : Filter τ)) fun n => (ite_eq_left (funext h.2 ▸ h.1)).symm), s.gives.2.eq]
  exact F.limit.lim_congr (h.mono fun i h => by simp only [m, h.2, h.1, ite_true])

theorem hom_eq_hom (f : ∀ j : F.I × τ, End (LocalRingAtPrime (F.p j.1)) (V j) →ₗ[LocalRingAtPrime (F.p j.1)] End (LocalRingAtPrime (F.p j.1)) (V' j)) (h : ∀ a, X.Small a → (Y.hom fun j => f j (a j)) = X.hom a) (a) :
    (Y.hom fun j => f j (a j)) = X.hom a := by
  obtain ⟨b, c, s, rfl, -⟩ := X.exists_small a
  rw [X.hom_add_huge, ← h b s, ← Y.hom_add_huge (fun j => f j (b j)) fun j => f j (c j)]; congr 1; ext1 j; simp

end

variable (F) in
abbrev primes : Primes F.scale := ⟨(F.p ·.1), (τ.N ·.2), (base F).tendsto_N⟩

variable (M : ℕ) [NeZero M] (P : F.Polys) {Λ : Levels W} (d : Disjoint P.low.sites Λ.sites)

abbrev lowModel : Action.Model F (fun j => Fin (F.low j) → LocalRingAtPrime (F.p j.1)) P.low.sites := ⟨_, fun _ => P.frame, fun _ => P.sites_frame, fun _ => Pi.basisFun ..⟩

include d in
theorem disjoint_charts (l) : Disjoint P.frame.chart.sites (Λ.frame l).chart.sites := Finset.disjoint_coe.1 (by rwa [← P.sites_frame, ← Λ.sites_frame l] at d)

abbrev bothModel : Action.Model F (fun j => Fin (F.low j) → Fin (Λ.width (F.p j.1 * M) j.2) → LocalRingAtPrime (F.p j.1)) (P.low.sites ∪ Λ.sites) :=
  have h (i : F.I) := Far.exists_tens P.frame _ (disjoint_charts P d (F.p i * M))
  ⟨fun i => (Width.N τ).mul (Λ.width (F.p i * M)), fun i => (h i).choose, fun i => by rw [(h i).choose_spec.1, P.sites_frame, Λ.sites_frame],
    fun _ => (Module.Basis.ofEquivFun (LinearEquiv.curry ..).symm).reindex finProdFinEquiv⟩

theorem mat_both (i n c) : (bothModel M P d).mat i n c =
    Matrix.reindex finProdFinEquiv finProdFinEquiv (.of fun u v => LocalRingAtPrime.toQbar _ (c (i, n) (Pi.single v.1 (Pi.single v.2 1)) u.1 u.2)) := by
  have {Z : Type} [CommRing Z] {a b : ℕ} (c : End Z (Fin a → Fin b → Z)) (u v) :
      letI e := (Module.Basis.ofEquivFun (LinearEquiv.curry Z Z (Fin a) (Fin b)).symm).reindex finProdFinEquiv
      c.toMatrix e e u v = c (Pi.single v.divNat (Pi.single v.modNat 1)) u.divNat u.modNat := by simp [LinearMap.toMatrix_apply]
  ext u v; exact congrArg (LocalRingAtPrime.toQbar _) (this ..)

theorem hom_both {c : ∀ j : F.I × τ, End (LocalRingAtPrime (F.p j.1)) (Fin (F.low j) → Fin (Λ.width (F.p j.1 * M) j.2) → LocalRingAtPrime (F.p j.1))} {a b}
    (s : (lowModel P).Small a) (t : (model F Λ fun i => F.p i * M).Small b)
    (h : ∀ j u u' v v', c j (Pi.single v (Pi.single v' 1)) u u' = a j (Pi.single v 1) u * b j (Pi.single v' 1) u') :
    (bothModel M P d).hom c = (lowModel P).hom a * (model F Λ fun i => F.p i * M).hom b := by
  rw [← Laurent.Op.graph_inj, (s.gives.2.mul t.gives.2).eq]
  refine (graph_hom _ (b := fun i n => ((lowModel P).mat i n a ⊗ₖ (model F Λ fun i => F.p i * M).mat i n b).reindex finProdFinEquiv finProdFinEquiv)
    (.of_forall fun i => ⟨((s i).kronecker (t i) fun _ _ => Adm.mul).submatrix .., fun n => (mat_both ..).trans (congrArg _ ?_)⟩)).trans
      (congrArg _ (funext fun i => congrArg _ ((Far.exists_tens P.frame _ (disjoint_charts P d (F.p i * M))).choose_spec.2.2 (s i) (t i))))
  ext u v; exact (congrArg (LocalRingAtPrime.toQbar _) (h ..)).trans ((map_mul ..).trans
    (congrArg₂ (LocalRingAtPrime.toQbar _ · * LocalRingAtPrime.toQbar _ ·) (LinearMap.toMatrix'_apply (a (i, n)) u.1 v.1) (LinearMap.toMatrix'_apply (b (i, n)) u.2 v.2)).symm)

def plane : Plane (primes F) P.low M :=
  have snd (b : ∀ j : F.I × τ, Matrix _ _ (LocalRingAtPrime (F.p j.1))) : ((bothModel M P d).hom fun j => ofMatrix (b j)) = (lowModel P).hom fun j => (b j).toLin' := by
    simpa using hom_eq_hom (lowModel P) (bothModel M P d) (fun j => ⟨⟨fun a => ofMatrix a.toMatrix', fun _ _ => LinearMap.ext fun _ => by ext; simp [add_mul, Finset.sum_add_distrib]⟩,
      fun _ _ => LinearMap.ext fun _ => by ext; simp [Finset.mul_sum, mul_assoc]⟩)
      (fun a s => (hom_both M P d s Action.Model.Gives.one.1 (by simp [Pi.single_apply, ite_apply])).trans (by rw [map_one, mul_one])) fun j => (b j).toLin'
  { unit := 1
    unit_pos := one_pos
    ratio := tendsto_const_nhds.congr fun j => (div_self (Nat.cast_ne_zero.2 (τ.N_pos j.2).ne')).symm
    var := var F Λ (fun i => F.p i * M) (NeZero.pos M) (F.p ·) (fun _ => ⟨1, by simp⟩) fun _ => rfl
    level _ := rfl
    sites := Λ.sites
    disjoint := d
    fst := (model F Λ fun i => F.p i * M).rep
    both := (bothModel M P d).rep
    both_fst := hom_eq_hom (model F Λ fun i => F.p i * M) (bothModel M P d) (fun j => ⟨⟨(·.compLeft _), fun _ _ => rfl⟩, fun _ _ => rfl⟩) fun a s =>
      (hom_both M P d Action.Model.Gives.one.1 s fun j u u' v v' => by
        change a j ((Pi.single v (Pi.single v' 1) : _ → _ → LocalRingAtPrime (F.p j.1)) u) u' = _; by_cases h : u = v <;> simp [h]).trans (by rw [map_one, one_mul])
    on_both b := (congrArg (On _ ·.graph) (snd b)).mpr ((lowModel P).rep.on _)
    act_eq {b} h := Lin.Map.graph_injective <| (P.low_act h).trans <| .symm <| (graph_toMap _).trans <| (congrArg _ (snd b)).trans <|
      graph_hom _ ((Integers.Orbits.entries_along.1 h).mono fun i h => ⟨h.adm, fun n => congrArg (Matrix.map · (LocalRingAtPrime.toQbar _)) (LinearMap.toMatrix'_toLin' (b (i, n)))⟩) }

theorem plane_both {c : ∀ j : F.I × τ, End (LocalRingAtPrime (F.p j.1)) (Fin (τ.N j.2) → Fin (Λ.width (F.p j.1 * M) j.2) → LocalRingAtPrime (F.p j.1))}
    {a : ∀ i n, Matrix (Fin (τ.N n) × Fin (Λ.width (F.p i * M) n)) (Fin (τ.N n) × Fin (Λ.width (F.p i * M) n)) Fld} (m : ∀ i, Adic.Admissible (a i))
    (h : ∀ᶠ i in F.𝒰, ∀ n u v, LocalRingAtPrime.toQbar (F.p i) (c (i, n) (Pi.single v.1 (Pi.single v.2 1)) u.1 u.2) = datum.emb (a i n u v)) : ((plane M P d).both.hom c).graph =
      F.limit.lim fun i => (Legs.Exact.op (W.wide datum.emb).toMatrices (P.frame.chart.tens (Λ.frame (F.p i * M)).chart (disjoint_charts P d _)) (a i)).graph :=
  (graph_hom (bothModel M P d) (b := fun i n => ((a i n).map datum.emb).reindex finProdFinEquiv finProdFinEquiv) (h.mono fun i h =>
    ⟨(Entries.of_admissible datum.emb (m i)).submatrix .., fun n => (mat_both ..).trans (congrArg _ (funext₂ (h n)))⟩)).trans
      (congrArg _ (funext fun i => congrArg _ ((Far.exists_tens P.frame _ (disjoint_charts P d (F.p i * M))).choose_spec.2.1 (m i))))

@[simp] theorem plane_unit : (plane M P d).unit = 1 := rfl
@[simp] theorem plane_sites : (plane M P d).sites = Λ.sites := rfl
@[simp] theorem plane_all : (plane M P d).all = P.low.sites ∪ Λ.sites := rfl

theorem plane_zeros (c : ∀ i, LocalRingAtPrime (F.p i)) (n) : (plane M P d).fst.zeros (c ·.1) n = Grid.zeros F Λ (fun i => F.p i * M) (fun i => LocalRingAtPrime.toQbar _ (c i)) n := zeros_model F Λ _ c n

theorem plane_polys {v} (z : 0 ≤ v) : (plane M P d).fst.polys v = Grid.polys F Λ (fun i => F.p i * M) v := polys_model F Λ _ z

end RankTwoForms.Component.JetRanks
