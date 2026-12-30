import Gln.GaussianModel.SteinbergForms.Crossing.Sections.ScaledApproximateIsomorphisms
import Gln.GaussianModel.SteinbergForms.Crossing.Sections.FrameFarNumber
import Gln.GaussianModel.SteinbergForms.HodgeMetric.Lengths.FrameMultiple
noncomputable section
namespace SteinbergForms.Sections
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms Filter Topology Asymptotics Filling Lifting Piece Lin.Sub
open SteinbergRankThree (Bop)
open Filling.Divisor (hodge)
open Cover.Lengths (probe Reads Merges Index)
open Maass.Reduction.ValuationRanks.Valuations (diag diag_apply)
open Lin.Map (mem_image mem_preimage image_le_iff)
variable {K : Lin} [Tensor K] {α β : Type} [Finite α] [Finite β] {U S : Set Site} {X B N : K.Sub Unit}

omit [Tensor K] in
theorem inf_ker_comp {γ : Type} [Finite γ] {f : K.Map β γ} {g : Mat α β} {P : K.Sub α} {V T : K.Sub β} (le : P.map g ≤ V) (e : V ⊓ f.ker = V ⊓ T) : P ⊓ (f.comp (.ofMat g)).ker = P ⊓ T.comap g := by
  rw [Lin.Map.ker, Lin.Map.preimage_comp, Lin.Map.preimage_ofMat, ← inf_eq_left.2 (map_le_iff.1 le), inf_assoc, inf_assoc, ← Lin.Sub.comap_inf, ← Lin.Sub.comap_inf, e]

theorem excess_relImage_add_le (Δ : K.Sub (α ⊕ β)) {Z A T : K.Sub α} {B} (le : Z ≤ A) (h : Z ≤ Δ.relPreimage B) :
    exc (Δ.relImage A) B + exc Z T ≤ exc A T + exc (Δ.relImage T) B := by
  have a : Δ.relImage (Z ⊔ T) ≤ Δ.relImage T ⊔ B := fun y m => by
    obtain ⟨_, k, r⟩ := mem_relImage.1 m
    obtain ⟨z, p, t, q, rfl⟩ := Lin.Sub.mem_sup.1 k
    obtain ⟨b, i, s⟩ := mem_relPreimage.1 (h p)
    exact Lin.Sub.mem_sup.2 ⟨y - b, mem_relImage.2 ⟨t, q, by simpa using r.sub s⟩, b, i, sub_add_cancel ..⟩
  have b := (excess_triangle₄ _ (Δ.relImage (Z ⊔ T)) B).trans (add_le_add (exc_relImage_le₂ Δ Δ A _) ((excess_mono₃ a le_rfl).trans (excess_sup_le₂ ..)))
  have c : exc A (Z ⊔ T) + exc Z T = exc A T := by simp only [exc, ← sup_assoc, sup_eq_left.2 le]; ring
  simp only [excess_self₃] at b; linarith

variable [SteinbergRankThree.Datum] {n : ℕ} [n.AtLeastTwo] [ValuedField K] {Y : Fibre n K} {Z : Y.Pt → Bool} (G : Gauge Y Z S) {D D' : Filling.Divisor n}
  {s : Finset (Filling.Divisor n)} {A : Y.Pt → K.Sub Unit} {Λ : Type} {l : Filter Λ} {u : Λ → ℝ}
set_option linter.unusedSectionVars false

variable (Y) in
abbrev top (D) (X : K.Sub Unit) (a) := Y.frame (D + hodge n a) ⊓ X.pow _

variable (Y) in
abbrev within (D s) (B : K.Sub Unit) (a) := (probe Y s (D + hodge n a)).preimage (B.pow _)

theorem image_probe_frame_eq_range : (probe Y s D).image (Y.frame D) = (probe Y s D).range := (Cover.Lengths.probed_eq s le_rfl).symm

theorem exists_scalar : ∃ c, ∀ D, Scalar G.sides (G.rep D) c := by
  obtain ⟨c, o, e, l⟩ := G.scalar
  have off : c.On Y.sitesᶜ := On.mono o (Set.empty_subset _)
  exact ⟨_, fun D => ⟨⟨_, G.pos, l⟩, o, fun a => by rw [G.rep_one]; dsimp only; rw [e, Y.actGerm_coe (.const off), Y.act_const _ off], (G.adic D).integral⟩⟩

theorem stable_top (D) (o : On (S \ Y.sites) X) : (G.rep D).Stable (top Y D X) := ⟨fun h m => ⟨(G.frames D).stable.mem h m.1, by
  obtain ⟨f, -, off, k⟩ := G.exists_form h
  rw [(k D).2.2]
  exact Twigs.image_pow_le (On.indep_compl o (On.mono ((k D).2.1.on off) (by grind))).symm (mem_image.2 ⟨_, m.2, rfl⟩)⟩, fun m => (G.frames D).stable.one m.1⟩

theorem stable_within {V} (st : (G.rep D).Stable V) (r : Reads Y A B) (o : ∀ y, On S (A y)) : (G.rep D).Stable (V ⊓ within Y D s B) := ⟨fun h m => ⟨st.mem h m.1, by
  obtain ⟨f, -, off, k⟩ := G.exists_form h
  rw [(k D).2.2]
  exact mem_preimage.2 (r.stable ⟨⟨_, (k D).2.1.mem⟩, (k D).2.1.off⟩ (fun y => (On.indep_compl (o y) (off y)).symm)
    (mem_image.2 ⟨_, mem_preimage.1 m.2, congr($((Cover.Lengths.testObject_act s (k D).2.1).symm) _)⟩))⟩, fun m => st.one m.1⟩

variable (D) in
def IsQuot (V T : ∀ a, K.Sub (Fin (Y.dim (D + hodge n a)))) (Q : Piece K G.sides) : Prop :=
  ∃ (st : (G.rep D).Stable V) (P : _) (φ : Piece.Hom ⟨G.adic D, st⟩ P), φ.image = Q ∧ φ.kernel.V = V ⊓ T

theorem exists_isQuot {V T} (st : (G.rep D).Stable V) (h : (G.rep D).Stable (V ⊓ T)) : ∃ Q, IsQuot G D V T Q :=
  have ⟨_, π, adic, comm, _, eq⟩ := Piece.exists_quot ⟨G.adic D, h⟩
  ⟨_, st, ⟨adic, st.image (comm.mono le_top)⟩, ⟨π, comm.mono le_top, fun _ => le_rfl⟩, rfl, funext fun a => (congrArg _ (eq a).1).trans (inf_left_idem ..)⟩

variable {G} in
theorem IsQuot.like {V T T' : Λ → _} {Q Q' : Λ → _} (h : ∀ j, IsQuot G D (V j) (T j) (Q j)) (k : ∀ j, IsQuot G D (V j) (T' j) (Q' j))
    (near : ∀ a, (fun j => dist (V j a ⊓ T j a) (V j a ⊓ T' j a)) =o[l] u) : Like (S := fun _ => G.sides) l u Q Q' := by
  choose _ _ φ a b using h
  choose _ _ ψ c d using k
  rw [← funext a, ← funext c]
  exact like_of_kernels φ ψ fun a => (near a).congr_left fun j => congr(dist ($(b j) a) ($(d j) a)).symm

theorem frame_le (wide : ∀ k, n ≤ Divisor.deg D k) {a b k} (e : b = a + Pi.single k 1) :
    Y.frame (D + hodge n b) ≤ Finset.univ.sup fun i => ((G.rep D).act a b (G.A.x k i)).image (Y.frame (D + hodge n a)) := by
  have le : (Finset.univ.sup fun i => ((G.rep D).act a b (G.A.x k i)).image (Y.frame (D + hodge n a))) ≤ Y.frame (D + hodge n b) :=
    Finset.sup_le fun i _ => (G.frames D).stable.image_le (Lifting.Forms.mem_hom (G.A.x_mem k i) e.symm)
  rw [← excess_eq_zero₂, ← excess_image_jet_eq le_rfl le_rfl le, excess_eq_zero₂, image_finsetSup, Y.gauss.image_jet]
  refine (frameSections_le_sup_coord Y k (e := fun _ => 1) (fun _ => zero_le_one) (by simpa [hodge] using le_add_of_le_of_nonneg (wide k) (b k).cast_nonneg)).trans (Finset.sup_mono_fun fun i _ => ?_)
  obtain ⟨f, -, shift, comm⟩ := exists_shift (D + hodge n b) G ⟨D, D, 1, (Frames.Acts.one le_rfl).mem, .one, fun _ => .one⟩ k i
  have one (F E) : (Y.gauss.onJets E 1).image (secs F E Y) = secs F E Y := (jet_range (.one le_rfl)).symm.trans (jet_part Y le_rfl)
  simp only [one] at shift comm
  rw [comm a b _ e, Y.gauss.image_jet, ← secs, shift, add_assoc, ← Divisor.hodge_plus, ← e]

theorem below_of_zero (wide : ∀ k, n ≤ Divisor.deg D k) {V : Λ → ∀ a, K.Sub (Fin (Y.dim (D + hodge n a)))} (st : ∀ j, (G.rep D).Stable (V j))
    (h : Below l u (fun _ => Y.frame (D + hodge n 0)) (V · 0)) (a) : Below l u (fun _ => Y.frame (D + hodge n a)) (V · a) := by
  have all {p : (Fin 2 → ℕ) → Prop} (zero : p 0) (step : ∀ a b k, b = a + Pi.single k 1 → p a → p b) : p a := by
    have many (a k) (h : p a) (t : ℕ) : p (a + Pi.single k t) := t.rec (by simpa) fun t => step _ _ k (by rw [Nat.succ_eq_add_one, Pi.single_add, add_assoc])
    convert many _ 1 (many 0 0 zero (a 0)) (a 1); ext k; fin_cases k <;> simp
  exact all (p := fun a => Below l u (fun _ => Y.frame (D + hodge n a)) (V · a)) h fun a b k e h =>
    (Below.finsetSup_le (s := .univ) (Z := (V · b)) fun i _ => (h.image fun _ => (G.rep D).act a b (G.A.x k i)).mono le_rfl fun j =>
      (st j).image_le (Lifting.Forms.mem_hom (G.A.x_mem k i) e.symm)).mono (fun j => by rw [Finset.sup_apply]; exact frame_le G wide e) le_rfl

variable (U) in
def _root_.SteinbergForms.Filling.Gauge.LiesOn : Prop := ∀ ⦃a b t⦄, t ∈ G.A.hom a b → ∃ f : Y.Pt → Bop K, (∀ y, (f y).On U) ∧
  ∀ D, Y.Acts (D + hodge n a) (D + hodge n b) f ∧ (G.rep D).act a b t = Y.act _ _ f

variable (Y D D' s U) in
structure Merging (N Q : K.Sub Unit) (W : ℕ) (ε : ℝ) where
  k : ℕ
  Δ : K.Sub (Fin k × Index Y s ⊕ Index Y s)
  merges : Merges U Y N Q ε Δ
  off : On Uᶜ N ∧ On Uᶜ Q
  onto : exc (probe Y s (D' + hodge n 0)).range (Δ.relImage (((probe Y s _).image (top Y D N 0)).right _)) ≤ ε
  count {a} : a ∈ Nets.window (Fin 2) W → k * exc (top Y D N a) (within Y D s Q a) ≤ rk (probe Y s (D' + hodge n a)).range + ε

namespace Merging
variable {Q : K.Sub Unit} {W : ℕ} {ε : ℝ} (m : Merging U Y D D' s N Q W ε)

def rel (a) := ((top Y D N a).right (Fin m.k)).prod (Y.frame (D' + hodge n a)) ⊓ (((probe Y s _).right _).prod (probe Y s _)).preimage m.Δ

theorem mem_rel {a z} : z ∈ m.rel a ↔ (Mat.fst.app z ∈ (top Y D N a).right _ ∧ Mat.snd.app z ∈ Y.frame _) ∧ m.Δ.Rel ((probe Y s _).right _ (Mat.fst.app z)) (probe Y s _ (Mat.snd.app z)) := by
  simp [rel, Lin.Sub.Rel, Function.comp_def, -mem_right]

theorem on_top (d : Disjoint Y.sites U) (o : On Uᶜ N) (a) : On Uᶜ (top Y D N a) := Class.inf _ (On.compl (Y.on_frame _) d.symm) (Class.pow _ o)

theorem on_rel (d : Disjoint Y.sites U) (a) : On Uᶜ (m.rel a) :=
  have p (D) : (On Uᶜ).HasMap (probe Y s D) := On.compl (Cover.Lengths.on_sites_testObject Y s D) d.symm
  Class.inf _ (Class.prod _ (Class.right _ (on_top d m.off.1 a)) (On.compl (Y.on_frame _) d.symm)) (((p _).right.prod (p _)).preimage m.merges.off)

theorem stable (lies : G.LiesOn U) (o : On (S \ Y.sites) N) (x : On (S \ Y.sites) X) : (both (copies (G.rep D) m.k) (G.rep D')).Stable fun a => m.rel a ⊓ X.pow _ := by
  have mem {a z} : z ∈ m.rel a ⊓ X.pow _ ↔ (Mat.fst.app z ∈ (top Y D (X ⊓ N) a).right _ ∧ Mat.snd.app z ∈ top Y D' X a) ∧
      m.Δ.Rel ((probe Y s _).right _ (Mat.fst.app z)) (probe Y s _ (Mat.snd.app z)) := by simp [mem_rel, forall_and]; tauto
  have a := stable_copies (stable_top G D (Class.inf _ x o)) m.k
  have b := stable_top G D' x
  have fst {α β γ δ : Type} [Finite α] [Finite β] [Finite γ] [Finite δ] (f : K.Map α β) (g : K.Map γ δ) (z) :
    Mat.fst.app (f.prod g z) = f (Mat.fst.app z) ∧ Mat.snd.app (f.prod g z) = g (Mat.snd.app z) := by simp
  refine ⟨fun {_ _ _ z} h k => ?_, fun {_ z} k => ?_⟩ <;> obtain ⟨⟨p, q⟩, r⟩ := mem.1 k
  swap
  · ext (i | i)
    exacts [by simpa using congrFun (a.one p) i, by simpa using congrFun (b.one q) i]
  rw [mem, (fst ..).1, (fst ..).2]
  refine ⟨⟨a.mem h p, b.mem h q⟩, ?_⟩
  obtain ⟨f, on, e⟩ := lies h
  have comm (D z) := congr($(Cover.Lengths.testObject_act s (e D).1) z)
  simp only [← fun D => (e D).2, Lin.Map.comp_apply] at comm
  convert m.merges.stable ⟨⟨_, (e D).1.mem⟩, (e D).1.off⟩ on r using 1
  · ext; simp [comm, diag_apply]
  · exact comm ..

theorem image_snd {a} (T) : (probe Y s _).image ((m.rel a ⊓ T.comap .fst).map .snd) ≤ m.Δ.relImage (((probe Y s _).right _).image T) :=
  image_le_iff.2 <| map_le_iff.2 fun _ k => Lin.Sub.mem_comap.2 (mem_preimage.2 (mem_relImage.2 ⟨_, mem_image.2 ⟨_, Lin.Sub.mem_comap.1 k.2, rfl⟩, (m.mem_rel.1 k.1).2⟩))

theorem excess_frame_map_snd_rel_le : exc (Y.frame _) ((m.rel 0).map .snd) ≤ ε := by
  refine le_trans ?_ m.onto
  rw [← Lin.Map.image_right]
  refine le_trans ?_ ((FilledFibreForms.excess_preimage₄ _ (Y.frame _) _).trans_le (excess_mono₃ (Lin.Map.image_mono _ le_top) le_rfl))
  refine (excess_mono₃ le_rfl fun y k => ?_).trans (excess_inf_of_le_ranked le_rfl).le
  obtain ⟨_, i, r⟩ := mem_relImage.1 (mem_preimage.1 k.1)
  obtain ⟨x, p, rfl⟩ := mem_image.1 i
  exact Lin.Sub.mem_map.2 ⟨Sum.elim x y, m.mem_rel.2 (by rw [show Mat.fst.app (Sum.elim x y) = x by simp, show Mat.snd.app (Sum.elim x y) = y by simp]; exact ⟨⟨p, k.2⟩, r⟩), by simp⟩

theorem excess_right_map_fst_rel_le_add {a} (h : a ∈ Nets.window (Fin 2) W) :
    exc ((top Y D N a).right _) ((m.rel a).map .fst ⊔ (top Y D N a ⊓ within Y D s Q a).right _) ≤ exc (Y.frame _) ((m.rel a).map .snd) + 2 * ε := by
  have le : (m.rel a).map .fst ≤ (top Y D N a).right _ := map_le_iff.2 fun _ k => Lin.Sub.mem_comap.2 (m.mem_rel.1 k).1.1
  have b := m.image_snd ((m.rel a).map .fst)
  rw [inf_eq_left.2 (map_le_iff.1 le_rfl)] at b
  have c := m.merges.exc_le .bot fun _ => Class.bot _
  simp only [sup_bot_eq, pow_bot, excess_bot₂] at c
  have d := (exc_relImage_le₂ m.Δ m.Δ _ ((Q.pow _).right _)).trans (add_le_add (excess_self₃ _).le ((excess_mono₃ le_rfl (show _ ≤ _ by
    rw [Lin.Map.image_right]; gcongr; exact image_le_iff.2 inf_le_right)).trans
    (((probe Y s _).right _).excess_image_le₄ ((m.rel a).map .fst) ((top Y D N a ⊓ within Y D s Q a).right _))))
  have e := (rk_le_rk_add_excess _ _).trans (add_le_add ((rk_mono b).trans ((rk_le_rk_add_excess ..).trans (add_le_add c d))) ((probe Y s _).excess_image_le₄ (Y.frame _) _))
  rw [image_probe_frame_eq_range] at e
  have f := m.count h
  rw [← excess_inf_of_le_ranked le_rfl, inf_comm _ (top ..), ← Nat.card_fin m.k, ← excess_right₃] at f
  generalize (top Y D N a ⊓ within Y D s Q a).right (Fin m.k) = T at e f
  have : exc ((top Y D N a).right _) ((m.rel a).map .fst ⊔ T) + exc ((m.rel a).map .fst) T = exc ((top Y D N a).right _) T := by simp only [exc, ← sup_assoc, sup_eq_left.2 le]; ring
  linarith

variable (r : Reads Y A B) (on : ∀ y, On U (A y))
include r on

theorem forth (a) : exc (m.rel a ⊓ ((within Y D s (Q ⊔ B) a).right _).comap .fst) ((within Y D' s B a).comap .snd) ≤ ε := by
  rw [Jets.excess_comap_eq, FilledFibreForms.excess_preimage₄]
  refine (excess_mono₃ ((m.image_snd _).trans ?_) le_rfl).trans (m.merges.exc_le r on)
  rw [Lin.Map.image_right]; gcongr; exact image_le_iff.2 le_rfl

theorem back (off : On Y.sitesᶜ N) (a) : exc (m.rel a ⊓ (within Y D' s B a).comap .snd) (((within Y D s (Q ⊔ B) a).right _).comap .fst) ≤ 3 * ε := by
  rw [Jets.excess_comap_eq, ← Lin.Map.preimage_right, FilledFibreForms.excess_preimage₄]
  have b := m.merges.le_exc r on (X := (probe Y s _).image (top Y D N a))
    ((Lin.Map.image_mono _ inf_le_right).trans (Twigs.image_pow_le (On.indep_compl (Cover.Lengths.on_sites_testObject ..) off)))
  rw [← excess_right₃, ← Lin.Map.image_right] at b
  have := excess_relImage_add_le m.Δ (Z := ((probe Y s _).right _).image ((m.rel a ⊓ (within Y D' s B a).comap .snd).map .fst)) (T := ((Q ⊔ B).pow _).right _) (B := B.pow _)
    (Lin.Map.image_mono _ (map_le_iff.2 fun _ k => Lin.Sub.mem_comap.2 (m.mem_rel.1 k.1).1.1))
    (image_le_iff.2 (map_le_iff.2 fun _ k => Lin.Sub.mem_comap.2 (mem_preimage.2 (mem_relPreimage.2 ⟨_, mem_preimage.1 (Lin.Sub.mem_comap.1 k.2), (m.mem_rel.1 k.1).2⟩))))
  linarith [m.merges.exc_le r on]

end Merging

theorem scaled_of_merging {s : Λ → _} {Q X B : Λ → K.Sub Unit} {A : Λ → _} {W : Λ → ℕ} {ε : Λ → ℝ} (m : ∀ j, Merging U Y D D' (s j) N (Q j) (W j) (ε j))
    (big : Tendsto W l atTop) (small : ε =o[l] u) (pos : ∀ j, 0 < u j) (wide : ∀ k, n ≤ Divisor.deg D' k) (lies : G.LiesOn U) (d : Disjoint Y.sites U)
    (oN : On (S \ Y.sites) N) (oX : ∀ j, On (S ∩ U) (X j)) (r : ∀ j, Reads Y (A j) (B j)) (on : ∀ j y, On U (A j y)) {M M' : Λ → _}
    (h : ∀ j, IsQuot G D (top Y D (X j ⊓ N)) (within Y D (s j) (Q j ⊔ B j)) (M j)) (k : ∀ j, IsQuot G D' (top Y D' (X j)) (within Y D' (s j) (B j)) (M' j)) :
    Scaled l (fun j => u j / (m j).k) u M M' := by
  choose _ _ φ a ker using h
  choose _ _ ψ b ker' using k
  rw [← funext a, ← funext b]
  obtain ⟨c, scalar⟩ := exists_scalar G
  have oU (j) := On.mono (oX j) Set.inter_subset_right
  obtain ⟨_, χ, eq, h⟩ := exists_kernel_eq_right_and_scaled (l := l) (fun _ => scalar D) φ (m · |>.k) pos
  have st (j) := (m j).stable G lies oN (X := X j) (On.mono (oX j) (by grind))
  let P (j) : Piece K G.sides := ⟨(((scalar D).copies (m j).k).both (scalar D')).adic, st j⟩
  have right (j a) : (top Y D (X j ⊓ N) a).right (Fin (m j).k) = (top Y D N a).right _ ⊓ (X j).pow _ := by ext; simp [forall_and]; tauto
  have map (j a) {κ : Type} [Finite κ] (f : Mat _ κ) : (Lin.Map.ofMat f).image ((P j).V a) = ((m j).rel a).map f ⊓ (X j).pow _ := by
    have := On.mono (oX j) Set.inter_subset_right
    rw [← Lin.Map.image_ofMat]; exact Twigs.image_inf_pow (On.indep_compl this (Class.HasMap.ofMat _)).symm (On.indep_compl this ((m j).on_rel d a)).symm
  have left (j a) : ((P j).V a).map .fst ≤ (top Y D (X j ⊓ N) a).right _ := (Lin.Map.image_ofMat ..).ge.trans <|
    (map j a .fst).trans_le ((inf_le_inf_right _ (map_le_iff.2 fun _ k => Lin.Sub.mem_comap.2 ((m j).mem_rel.1 k).1.1)).trans (right j a).ge)
  have last (j a) : ((P j).V a).map .snd ≤ top Y D' (X j) a := (Lin.Map.image_ofMat ..).ge.trans <|
    (map j a .snd).trans_le (inf_le_inf_right _ (map_le_iff.2 fun _ k => Lin.Sub.mem_comap.2 ((m j).mem_rel.1 k).1.2))
  have onto := below_of_zero G wide (V := fun j a => (Lin.Map.ofMat .snd).image ((m j).rel a ⊓ (⊤ : K.Sub Unit).pow _))
    (fun j => ((m j).stable G lies oN (Class.top _)).image fun _ _ _ _ _ _ => by simp [-Lin.Map.right_apply]) (.below_of_excess_le small fun j => by simpa using (m j).excess_frame_map_snd_rel_le)
  simp only [pow_top, inf_top_eq, Lin.Map.image_ofMat] at onto
  refine h.trans (.of_like ((like_comp (P := P) χ (fun j => ⟨fun _ => .ofMat .fst, fun _ _ _ _ _ _ => by simp [P, -Lin.Map.right_apply], fun a => ?_⟩) fun a => ?_).symm.trans
    ((like_of_kernels _ _ fun a => ?_).trans (like_comp (P := P) ψ (fun j => ⟨fun _ => .ofMat .snd, fun _ _ _ _ _ _ => by simp [P, -Lin.Map.right_apply], fun a => ?_⟩) fun a => ?_))))
  · exact (Lin.Map.image_ofMat ..).trans_le (left j a)
  · have : Below l u (fun j => (top Y D N a).right (Fin (m j).k)) fun j => ((m j).rel a).map .fst ⊔ (top Y D N a ⊓ within Y D (s j) (Q j) a).right _ :=
      (IsBigO.of_norm_eventuallyLE ((eventually_all.2 fun k => big.eventually_ge_atTop (a k)).mono fun j h =>
        (Real.norm_of_nonneg (exc_nonneg ..)).trans_le ((m j).excess_right_map_fst_rel_le_add (Finset.mem_Iic.2 h)))).trans_isLittleO (IsLittleO.add (onto a) (small.const_mul_left 2))
    refine (this.inf (.rfl (X := fun j => (X j).pow _))).mono (fun j => (right j a).le) fun j => ?_
    refine (sup_inf_pow (On.indep_compl (oU j) (Class.map _ ((m j).on_rel d a))).symm (On.indep_compl (oU j) (Class.right _ (Class.inf _ (Merging.on_top d (m j).off.1 a)
      (Class.HasMap.preimage (On.compl (Cover.Lengths.on_sites_testObject ..) d.symm) (Class.pow _ (m j).off.2))))).symm).trans_le (sup_le_sup (map ..).ge ?_)
    rw [eq, ker]; intro; simp +contextual [show ∀ x ∈ Q j, x ∈ Q j ⊔ B j from fun _ m => le_sup_left (a := Q j) m]
  · have x (j) := inf_ker_comp (f := (χ j).app a) (left j a) ((eq j a).trans ((congrArg _ (congrFun (ker j) a)).trans (right_inf ..)))
    have y (j) := inf_ker_comp (f := (ψ j).app a) (last j a) (congrFun (ker' j) a)
    refine (small.add (small.const_mul_left 3)).of_abs_le fun j => (abs_dist.trans (congrArg₂ dist (x j) (y j))).trans_le ?_
    have key {C E : K.Sub _} : exc ((P j).V a ⊓ C) ((P j).V a ⊓ E) ≤ exc ((m j).rel a ⊓ C) E := by
      rw [inf_comm _ E, excess_inf_of_le_ranked inf_le_left]; exact excess_mono₃ (inf_le_inf_right _ inf_le_left) le_rfl
    exact (dist_eq_excess_add_excess ..).trans_le (add_le_add (key.trans ((m j).forth (r j) (on j) a)) (key.trans ((m j).back (r j) (on j) (On.mono oN (Set.sdiff_subset_compl ..)) a)))
  · exact (Lin.Map.image_ofMat ..).trans_le (last j a)
  exact ((onto a).inf (.rfl (X := fun j => (X j).pow _))).mono le_rfl fun j => le_sup_of_le_left (map ..).ge

end SteinbergForms.Sections
