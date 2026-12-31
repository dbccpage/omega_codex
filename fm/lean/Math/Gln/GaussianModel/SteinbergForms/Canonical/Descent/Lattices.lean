import Gln.GaussianModel.SteinbergForms.Canonical.Descent.OptimalRationalLattice
import Gln.GaussianModel.SteinbergForms.Canonical.RationalFunctions

noncomputable section
namespace SteinbergForms.Canonical
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Lin.Sub Filter
open Cover.Rational (Spanned)

variable {κ a : Type} [Finite κ] [Finite a] {L U R : Set Site} {θ η δ ε e c μ : ℝ}

section
variable {K : Lin} [Tensor K] [ValuedField K] {A : K.Sub Unit} {X J J' : K.Mod κ}

theorem len_preact_sup (f : K.Map κ a) {J} (i : f.act (ball 0) ≤ ball 0) (x : X ≤ ball 0) (j : ball θ ≤ J) (oA : On Lᶜ A) (of : On L f.graph) (oJ : Lies L J := by sites) :
    len X (f.submodulePreimage J ⊔ sub (A.pow κ)) = len (f.act X) (J ⊔ sub (A.pow a)) := by
  have b : ball θ ≤ f.submodulePreimage J := act_le_iff.1 ((act_ball_le i θ).trans j)
  have l : f.submodulePreimage J ⊔ sub (A.pow κ) ≤ f.submodulePreimage (J ⊔ sub (A.pow a)) := sup_le (preact_mono _ le_sup_left) (act_le_iff.1 (le_sup_of_le_right (act_pow_le f A)))
  have w := torsion le_rfl (le_sup_of_le_left (b := sub (A.pow κ)) b) (s := 0)
  have h := len_le_add_lost x l w
  rw [← len_image f (ball 0) _ (torsion i (le_sup_of_le_left j)), len_sup_pow (ball 0) _ A oA (by sites) (lies_preact of oJ) (torsion le_rfl b),
    len_sup_pow (f.act (ball 0)) J A oA (w := torsion i j), len_image f _ J (torsion i j)] at h
  rw [len_image f X _ (torsion ((act_mono f x).trans i) (le_sup_of_le_left j))]
  linarith [len_mono_right X l (x.trans_within w)]

theorem len_sup_le_near {W : K.Sub Unit} (x : X ≤ (lat W).pow κ) (j : ball θ ≤ J) (j' : ball θ ≤ J') (d : Disjoint L U) (oA : On U A) (oW : On (L ∪ U)ᶜ W) (o : Lies L J)
    (o' : Lies L J') : len X (J ⊔ sub (A.pow κ)) ≤ len X (J' ⊔ sub (A.pow κ)) + rk W * exc ⊤ A * len (ball 0 ⊓ J') J := by
  have e {J : K.Mod κ} (j : ball θ ≤ J) (o : Lies L J) : len ((lat W).pow κ) (J ⊔ sub (A.pow κ)) = rk W * (exc ⊤ A * len (ball 0) J) := by
    rw [← len_sup_pow (U := L) (ball 0) J A (by sites) (w := torsion le_rfl j), ← len_lat_smul W (ball 0) _ oW (w := torsion le_rfl (le_sup_of_le_left j))]; simp
  have w : (lat W).pow κ ≲ J ⊓ J' ⊔ sub (A.pow κ) := torsion (s := 0) (by grw [lat_le_ball, ball_pow]) (le_sup_of_le_left (le_inf j j'))
  have h := len_le_add_lost x (sup_le_sup_right inf_le_right _) w
  rw [e j' o', e (le_inf j j') (by sites), len_eq_of_le_right (ball 0) inf_le_right (torsion le_rfl (le_inf j j')), len_inf_of_le inf_le_right] at h
  linarith [len_mono_right X (sup_le_sup_right (inf_le_left (b := J')) _) (x.trans_within w)]

theorem preact_eq_comap (f : K.Map κ a) {Z} (G) (l : f.act (ball θ) ≤ Z) : f.submodulePreimage (Z ⊔ sub G) = ((ball θ).prod Z ⊔ sub (f.graph ⊔ G.map .inr)).comap .inl := by
  ext x; rw [mem_preact, Lin.Sub.mem_comap, Hom.map_sup, Hom.map_map, Hom.map_graph]
  constructor
  · intro h
    obtain ⟨z, a, g, b, e⟩ := mem_sup.1 h
    refine mem_sup.2 ⟨Sum.elim 0 (-z), mem_prod.2 ⟨zero_mem _, neg_mem a⟩, _, mem_sup.2 ⟨Sum.elim x (z + g), Lin.Map.mem_graph.2 e.symm, _, mem_map.2 ⟨_, neg_mem b, rfl⟩, rfl⟩, ?_⟩
    ext (i | i) <;> simp
  · intro h
    obtain ⟨z, a, _, m, e⟩ := mem_sup.1 h
    obtain ⟨v, b, _, ⟨g, c, rfl⟩, rfl⟩ := mem_sup.1 m
    obtain rfl : x = (fun i => z (.inl i)) + fun i => v (.inl i) := funext fun i => by simpa using (congrFun e (.inl i)).symm
    rw [_root_.map_add, Lin.Map.mem_graph.1 b, show (fun k => v (.inr k)) = -((fun k => z (.inr k)) + g) from eq_neg_of_add_eq_zero_left
      (funext fun i => by simpa [add_left_comm] using congrFun e (.inr i))]
    exact add_mem (le_sup_left (a := Z) (l ((mem_act _).2 ⟨_, (mem_prod.1 a).1, rfl⟩))) (neg_mem (mem_sup.2 ⟨_, (mem_prod.1 a).2, _, c, rfl⟩))

@[simp] theorem preact_mat (f : Mat κ a) (M : K.Mod a) : (Lin.Map.ofMat f).submodulePreimage M = M.comap f := by ext; simp [mem_preact]

end

variable {n : ℕ} {ι : Type} {C : ι → Chart n} {Q : Common C}

variable (Q) in
theorem Common.spanned_ball (t) : Spanned Q.k (ball t : Q.F.Mod a) := by simpa using (Q.ground.lat (ι := a) (Class.top _)).twist Q.ground t

theorem Common.Near.exists_off {H : Family C a} (h : Q.Near η H) (l : L.Countable) (r : R.Countable) (d : Disjoint R L) (o : ∀ p y, On L (H p y)) :
    ∃ (B : Family C a) (S : _), Q.Mem B ∧ L ⊆ S ∧ S.Countable ∧ Disjoint R S ∧ (∀ p y, On S (B p y)) ∧ ∀ p, ((C p).mean fun y => dist (H p y) (B p y)) ≤ η := by
  obtain ⟨B, m, h⟩ := h
  obtain ⟨S, s, b⟩ := Q.exists_on m
  obtain ⟨g, fix, off⟩ := exists_perm_disjoint l s r d
  refine ⟨_, L ∪ g '' S, Q.perm g m, by simp, l.union (s.image g), d.union_right off, fun p y => On.inr (On.image (b p y) g), fun p => (h p).trans_eq' ?_⟩
  congr! 2 with y; conv_rhs => rw [← On.fixed (o p y) fix]
  simp

variable (Q) in
def Common.Lattice (L : Set Site) (θ η : ℝ) (I : ∀ p, (C p).Pt → (C p).K.Mod κ) : Prop := ∃ (a : Type) (_ : Finite a) (f : Mat κ a) (Z : Q.F.Mod a) (H : _),
  Spanned Q.k Z ∧ Z ∈ Set.Icc (ball θ) (ball 0) ∧ Lies L Z ∧ Q.Near η H ∧ (∀ p y, On L (H p y)) ∧ (fun p y => (Q.mod p Z ⊔ sub (H p y)).comap f) = I

namespace Common.Lattice
variable {I : ∀ p, (C p).Pt → (C p).K.Mod κ} (h : Q.Lattice L θ η I)
include h

theorem le (p y) : ball θ ≤ I p y ∧ Lies L (I p y) := by
  obtain ⟨a, _, f, Z, H, sZ, z, oZ, -, o, rfl⟩ := h
  have : Lies L (Q.mod p Z) := by simpa
  exact ⟨(ball_le_comap ..).trans (comap_mono _ (le_sup_of_le_left (by simpa using (Q.mod p).mono z.1))), by dsimp only; sites⟩

theorem lattice_preact {t : ∀ p, (C p).Pt → (C p).K.Map a κ} (m : Q.NearMap δ t) (i : ∀ p y, (t p y).act (ball 0) ≤ ball 0) (ot : ∀ p y, On L (t p y).graph) (pθ : 0 < θ) :
    Q.Lattice L θ (δ + η) fun p y => (t p y).submodulePreimage (I p y) := by
  obtain ⟨b, _, f, Z, H, sZ, z, oZ, near, o, rfl⟩ := h
  refine ⟨_, inferInstance, .inl, (ball θ).prod Z, _, (Q.spanned_ball θ).prod sZ, ⟨by grw [← z.1, ball_prod], by grw [z.2, ← pθ, ball_prod]⟩, by sites,
    (((NearMap.ofMat f).comp m).sup (near.map .inr)).mono (by simp) fun _ _ => rfl,
    fun p y => Class.sup _ (Class.HasMap.comp (Class.HasMap.ofMat f) (ot p y)) (Class.map _ (o p y)), funext₂ fun p y => ?_⟩
  rw [Lax.map_prod, IsScalingEmbedding.mod_ball, div_one, ← preact_eq_comap, preact_comp, preact_mat]
  grw [act_comp, act_ball_le (i p y), act_le_iff, preact_mat, ← z.1]; simpa using ball_le_comap ..

theorem exists_best {A : Family C Unit} {T : Q.F.Sub Unit} (m : Q.Mem A) (rT : Q.k T) (cL : L.Countable) (cU : U.Countable) (cR : R.Countable) (d : Disjoint U L) (dR : Disjoint R (L ∪ U))
    (oA : ∀ p y, On U (A p y)) (oT : On U T) (rank : ∀ p y, exc ⊤ (A p y) = μ) (pμ : 0 < μ) (pθ : 0 < θ) (pc : 0 < c) (pε : 0 < ε) :
    ∃ (N : Q.F.Mod κ) (S : _), Spanned Q.k N ∧ L ⊆ S ∧ S.Countable ∧ Disjoint (R ∪ U) S ∧ Lies (S ∪ U) N ∧ N ≤ (lat T).pow κ ∧ (lat T).pow κ ≲ N ∧ ∀ p,
      (∀ W, On (S ∪ U)ᶜ W → ∀ M ≤ (lat (Q.emb p T ⊓ W)).pow κ,
        len M (Q.mod p N) ≤ c * (((C p).mean fun y => len M (I p y ⊔ sub ((A p y).pow κ))) + rk W * μ * θ * η) + ε) ∧
      ∀ X ≤ (lat (Q.emb p T)).pow κ, c * ((C p).mean fun y => len (Q.mod p N) (I p y ⊔ sub ((A p y).pow κ))) ≤
        len ((lat (Q.emb p T)).pow κ) (X ⊔ twist θ ((lat (Q.emb p T)).pow κ)) + c * (((C p).mean fun y => len X (I p y ⊔ sub ((A p y).pow κ))) + 2 * μ * θ * η) + ε := by
  have hI := h.le
  obtain ⟨a, _, f, Z, H, sZ, z, oZ, near, o, eI⟩ := h
  obtain ⟨B, S, mB, sS, cS, dS, oB, near⟩ := near.exists_off cL (cR.union cU) (by sites) o
  have hJ := le (Q := Q) ⟨a, inferInstance, f, Z, B, sZ, z, Lies.mono oZ sS, mB.near, oB, rfl⟩
  have i : (lat T).pow κ ≤ ball 0 := by grw [lat_le_ball, ball_pow]
  obtain ⟨N, mem, sN, oN, opt⟩ := Q.exists_optimal (mB.sup (m.pow a)) f θ ⟨z.1, z.2.trans (by gcongr; linarith)⟩ (twist_le ((lat T).pow κ) pθ.le) (within_twist ..)
    (i.trans (by gcongr; linarith)) (by grw [i, ← z.1]; simpa using ball_le_comap ..) pc pε (cS.union cU) cR (by sites) (by sites)
    ⟨sZ, (Q.ground.lat rT).pow.twist Q.ground θ, (Q.ground.lat rT).pow⟩
  obtain ⟨V, sV, cV, oN⟩ := Lies.exists_countable oN
  refine ⟨N, S ∪ V \ U, sN, by sites, cS.union (cV.mono Set.sdiff_subset), by sites, by sites, mem.2, (within_twist ..).trans_le mem.1, fun p => ?_⟩
  replace opt := opt p
  rw [IsScalingEmbedding.mod_twist, Lax.map_pow, IsScalingEmbedding.mod_lat, div_one] at opt
  have z₁ : ball θ ≤ Q.mod p Z := by simpa using (Q.mod p).mono z.1
  have oZ' : Lies L (Q.mod p Z) := by simpa
  set J := fun y => (Q.mod p Z ⊔ sub (B p y)).comap f
  have e {X} (x : X ≤ ball 0) y : len X ((Q.mod p Z ⊔ sub (B p y ⊔ (A p y).pow a)).comap f) = len X (J y ⊔ sub ((A p y).pow κ)) := by
    have i : (Lin.Map.ofMat f : (C p).K.Map _ _).act (ball 0) ≤ ball 0 := by rw [act_le_iff, preact_mat]; exact ball_le_comap ..
    simp only [J, ← preact_mat]
    rw [len_preact_sup (L := S) _ i x (le_sup_of_le_left z₁) (by sites) (Class.HasMap.ofMat f), len_image _ _ _ (torsion ((act_mono _ x).trans i) (z₁.trans (by order))),
      Hom.map_sup, sup_assoc]
  have l (G G') : len (ball 0 ⊓ (Q.mod p Z ⊔ sub G').comap f) ((Q.mod p Z ⊔ sub G).comap f) ≤ θ * dist G G' := by
    have i : (ball 0 ⊓ (Q.mod p Z ⊔ sub G').comap f).map f ≤ ball 0 := map_le_iff.2 (inf_le_of_left_le (ball_le_comap ..))
    grw [← len_map _ _ _ (torsion i (le_sup_of_le_left z₁)), len_sub_le _ _ G G' pθ.le (by grw [i]; simpa), len_of_le (map_le_iff.2 inf_le_right), excess_le_dist₂, dist_comm, zero_add]
  have cmp {W X} (oW : On (S ∪ U)ᶜ W) (x : X ≤ (lat W).pow κ) : |((C p).mean fun y => len X (J y ⊔ sub ((A p y).pow κ))) -
      (C p).mean fun y => len X (I p y ⊔ sub ((A p y).pow κ))| ≤ rk W * μ * θ * η := by
    have i : X ≤ ball 0 := by grw [x, lat_le_ball, ball_pow]
    have b₁ : Bdd fun y => len X (J y ⊔ sub ((A p y).pow κ)) := bdd_len θ (fun _ => i) fun y => le_sup_of_le_left (hJ p y).1
    have b₂ : Bdd fun y => len X (I p y ⊔ sub ((A p y).pow κ)) := bdd_len θ (fun _ => i) fun y => le_sup_of_le_left (hI p y).1
    have := rk_nonneg W
    grw [← Weight.map_sub, ← near p, ← Weight.const_mul]
    refine (C p).mean.abs_le.trans ((C p).mean.mono fun y => ?_)
    have u := len_sup_le_near x (hJ p y).1 (hI p y).1 (by sites) (oA p y) oW (hJ p y).2 (Lies.mono (hI p y).2 sS)
    have v := len_sup_le_near x (hI p y).1 (hJ p y).1 (by sites) (oA p y) oW (Lies.mono (hI p y).2 sS) (hJ p y).2
    subst eI
    grw [rank, l] at u v
    rw [dist_comm] at u; exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩
  have iT {X} (x : X ≤ (lat (Q.emb p T)).pow κ) : X ≤ ball 0 := by grw [x, lat_le_ball, ball_pow]
  refine ⟨fun W oW M l => ?_, fun X x => ?_⟩
  · have x := l.trans (pow_mono (lat_mono inf_le_left))
    refine (opt.above x).trans ?_; gcongr
    refine ((C p).mean.mono (fun y => len_mono_right M le_sup_right ((x.trans_within opt.within).trans_le (opt.le y))) (opt.bdd x) (opt.bdd x fun _ => le_rfl)).trans ?_
    simp only [e (iT x)]; linarith [le_of_abs_le (cmp (W := W) (by sites) (l.trans (pow_mono (lat_mono inf_le_right))))]
  · have k := opt.below x
    simp only [e (iT x), e (iT opt.mem.2)] at k
    have u := le_of_abs_le (cmp (W := ⊤) (by sites) (by simpa using iT x))
    have v := neg_le_of_abs_le (cmp (W := ⊤) (by sites) (by simpa using iT opt.mem.2))
    simp only [rk_top, Nat.card_unique, Nat.cast_one] at u v
    linear_combination k + c * (u + v)

end Common.Lattice
end SteinbergForms.Canonical
