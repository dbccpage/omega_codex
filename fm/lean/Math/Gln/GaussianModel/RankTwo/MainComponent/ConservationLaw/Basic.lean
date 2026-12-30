import Gln.GaussianModel.RankTwo.Points.Grid.OrdinaryModules
import Gln.GaussianModel.RankTwo.Foundations.LatticeBases.Operators
import Gln.GaussianModel.RankTwo.Foundations.ValuedFields.Generators

noncomputable section
namespace RankTwoForms.Component.JetRanks
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField Filter Topology Finset
open GaussianFoundations.Laurent (Op)

variable {ι κ α : Type} [Finite ι] [Finite κ]

section
variable {L L' : Lin}

def toMap (f : Op L) : L.Map Unit Unit := ⟨fun x _ => f (x ()), f.graph, by simp [funext_iff, Unique.forall_iff]⟩

@[simp] theorem toMap_apply (f : Op L) (x) : toMap f x = fun _ => f (x ()) := rfl

@[simp] theorem graph_toMap (f : Op L) : (toMap f).graph = f.graph := rel_ext (by simp [funext_iff, Unique.forall_iff])

def ofOps (a : κ → ι → Op L) : L.Map ι κ := .comp (.ofMat (.pull (·, ()))) (.comp (.matrix fun k i => toMap (a k i)) (.ofMat (.pull Prod.fst)))

@[simp] theorem ofOps_apply [Fintype ι] (a : κ → ι → Op L) (x) : ofOps a x = fun k => ∑ i, a k i (x i) := by simp [ofOps]

theorem onMap_toMap (φ : Hom L L') (f : Op L) : φ.onMap (toMap f) = toMap (f.map φ) := Lin.Map.graph_injective (by
  rw [← φ.map_graph, graph_toMap, graph_toMap, Op.graph_map])

theorem onMap_ofOps (φ : Hom L L') (a : κ → ι → Op L) : φ.onMap (ofOps a) = ofOps fun k i => (a k i).map φ := by simp [ofOps, onMap_toMap]

theorem hasMap_ofOps {P : Class L} {a : κ → ι → Op L} (h : ∀ k i, P (a k i).graph) : P.HasMap (ofOps a) :=
  .comp (.ofMat _) (.comp (.matrix fun k i => by simpa [Class.HasMap] using h k i) (.ofMat _))

open Classical in
variable (κ) in
def diag (f : Op L) : L.Map κ κ := ofOps fun k i => if k = i then f else 0

@[simp] theorem diag_apply (f : Op L) (x) : diag κ f x = fun k => f (x k) := by
  have := Fintype.ofFinite κ; classical simp [diag, DFunLike.ite_apply]

theorem onMap_diag (φ : Hom L L') (f : Op L) : φ.onMap (diag κ f) = diag κ (f.map φ) := by
  rw [diag, onMap_ofOps, diag]; congr 1; ext k i : 2; split_ifs; exacts [rfl, map_zero (Op.mapHom φ)]

theorem image_diag (f : Op L) (Y : L.Sub Unit) : (diag κ f).image (Y.pow κ) = ((toMap f).image Y).pow κ := by
  ext y; simp only [Lin.Map.mem_image, Lin.Sub.mem_pow, diag_apply]
  refine ⟨by rintro ⟨x, m, rfl⟩ k; exact ⟨_, m k, rfl⟩, fun h => ?_⟩
  choose x m e using h; exact ⟨(x · ()), m, funext fun k => congrFun (e k) ()⟩

theorem excess_image₂ [Ranked L] (f : L.Map ι κ) (X Y) : exc (f.image X) Y = exc X (f.preimage Y) := by
  have a := f.rk_exact X; have b := f.rk_exact (X ⊓ f.preimage Y)
  rw [f.image_inf_preimage, inf_assoc, inf_of_le_right (f.preimage_mono bot_le)] at b
  rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂]; linarith

end

variable {K : Lin} [Tensor K] [ValuedField K] {X Y Z : K.Mod ι} {X' Y' Z' : K.Mod κ} {M N : K.Mod Unit} {S : Set Site} {t : ℝ} {s : Finset α}
  {f : K.Map ι κ} {V : α → K.Mod ι}

class Bounded (Y : K.Mod ι) : Prop where
  out : Y ≲ ball 0

class Full (Y : K.Mod ι) : Prop where
  out : ball 0 ≲ Y

class Avoids (S : Set Site) (Y : K.Mod ι) : Prop where
  out : Lies Sᶜ Y

theorem within_of_full [h : Bounded Y] [k : Full Z] : Y ≲ Z := h.1.trans k.1

instance : Bounded (ball t : K.Mod ι) := ⟨by within⟩
instance {A : K.Sub ι} : Bounded (lat A) := ⟨by within⟩
instance [h : Bounded Y] : Bounded (twist t Y) := ⟨by within [h.1]⟩
instance [h : Bounded Y] : Bounded (Y ⊓ Z) := ⟨by within [h.1]⟩
instance [h : Bounded Y] [k : Bounded Z] : Bounded (Y ⊔ Z) := ⟨by within [h.1, k.1]⟩
instance [h : Bounded N] : Bounded (N.pow κ) := ⟨let ⟨t, l⟩ := h.1; ⟨t, by rw [← ball_pow, Lax.map_pow]; gcongr⟩⟩

instance : Full (ball t : K.Mod ι) := ⟨by within⟩
instance [h : Full Y] : Full (twist t Y) := ⟨by within [h.1]⟩
instance [h : Full Y] : Full (Y ⊔ Z) := ⟨by within [h.1]⟩
instance [h : Full Z] : Full (Y ⊔ Z) := ⟨by within [h.1]⟩
instance [h : Full Y] [k : Full Z] : Full (Y ⊓ Z) := ⟨by within [h.1, k.1]⟩
instance [h : Full N] : Full (N.pow κ) := ⟨let ⟨t, l⟩ := h.1; ⟨t, by rw [← ball_pow, Lax.map_pow]; gcongr⟩⟩
instance [h : ∀ a, Full (V a)] : Full (s.inf V) := inf_induction ⟨0, le_top⟩ (fun _ _ _ _ => inferInstance) fun a _ => h a

instance : Avoids S (ball t : K.Mod ι) := ⟨by sites⟩
instance [h : Avoids S Y] : Avoids S (twist t Y) := ⟨by sites [h.1]⟩
instance [h : Avoids S Y] [k : Avoids S Z] : Avoids S (Y ⊔ Z) := ⟨by sites [h.1, k.1]⟩
instance [h : Avoids S Y] [k : Avoids S Z] : Avoids S (Y ⊓ Z) := ⟨by sites [h.1, k.1]⟩
instance [h : Avoids S N] : Avoids S (N.pow κ) := ⟨by sites [h.1]⟩
instance [h : ∀ a, Avoids S (V a)] : Avoids S (s.inf V) := inf_induction ⟨Class.top _⟩ (fun _ _ _ _ => inferInstance) fun a _ => h a

scoped macro_rules | `(tactic| within) => `(tactic| ((try with_reducible intros); exact within_of_full))

theorem lies (S) (Y : K.Mod ι) [h : Avoids S Y] : Lies Sᶜ Y := h.1

theorem act_diag_pow {f : Op K} (h : On S f.graph) (N : K.Mod Unit) [o : Avoids S N] : (diag κ f).act (N.pow κ) = (opImage f (ball 0) * N).pow κ := by
  rw [Lin.Map.act, onMap_diag, image_diag, ← Points.Grid.opImage_eq_mul (by sites [o.1]), Lin.Map.image, graph_toMap, Op.graph_map]; rfl

theorem act_diag_le {f : Op K} (h : On S f.graph) (i : opImage f (ball 0) ≤ ball 0) (Y : K.Mod κ) [o : Avoids S Y] : (diag κ f).act Y ≤ Y := by
  obtain ⟨R, r, e⟩ := (by sites [o.1] : Apart Y (sub f.graph)).exists_image
  have k : (diag _ f).act (sub R) ≤ sub R := by
    rw [act_sub, sub_le_sub_iff_le, Lin.Map.image_le_iff]; exact fun x m => by simpa using Op.apply_mem (x := f) (by sites) m
  have b : (diag κ f).act (ball 0) ≤ ball 0 := by rw [← ball_pow, act_diag_pow h, mul_ball_eq, twist_zero]; gcongr
  rw [act_le_iff] at k b ⊢; rw [← e]; intro y m
  obtain ⟨x, m, r⟩ := mem_relImage.1 m
  refine (mem_preact _).2 (mem_relImage.2 ⟨_, (mem_preact _).1 (b m), ?_⟩)
  unfold Lin.Sub.Rel; convert (mem_preact _).1 (k r) using 1; ext (_ | _) <;> simp [onMap_diag]

theorem len_inf_pow {P : K.Sub Unit} (h : On S P) (Y Z : K.Mod κ) [y : Avoids S Y] [z : Avoids S Z] (w : Y ≲ Z := by within) :
    len (Y ⊓ (sub P).pow κ) Z = rk P * len Y Z := by
  have := y.1; have := z.1
  rw [← fibreRank_lat, ← len_smul_right _ _ _ w, lat_smul, lat_smul, len_inf_of_le inf_le_right]

theorem len_pow_inf {P : K.Sub κ} (h : On S P) (M N : K.Mod Unit) [y : Avoids S M] [z : Avoids S N] (w : M ≲ N := by within) :
    len (M.pow κ ⊓ sub P) (N.pow κ) = rk P * len M N := by
  have := y.1; have := z.1
  rw [← fibreRank_lat, mul_comm, ← len_smul_left _ _ _ w, smul_lat, smul_lat, inf_comm _ (N.pow κ), inf_comm, len_inf_of_le inf_le_left]

theorem gens_pow_inf {P : K.Sub κ} (h : On S P) (M N : K.Mod Unit) [y : Avoids S M] [z : Avoids S N] : gens (M.pow κ ⊓ sub P) (N.pow κ) ≤ rk P * gens M N := by
  have := y.1; have := z.1
  refine (gens_anti _ (inf_le_right (a := sub P))).trans_eq (tendsto_nhds_unique (tendsto_gens ..) (((tendsto_gens M N).const_mul _).congr fun t => ?_))
  rw [inf_comm (M.pow κ), ← smul_lat (I := M), ← smul_lat (I := N), ← twist_smul, ← sup_smul_eq, len_smul_left _ _ _ ⟨t, le_sup_right⟩, fibreRank_lat]; ring

theorem preact_finsetInf (f : K.Map κ ι) : f.submodulePreimage (s.inf V) = s.inf fun a => f.submodulePreimage (V a) := by ext; simp [mem_preact]

theorem preact_comp {μ : Type} [Finite μ] (f : K.Map ι κ) (g : K.Map μ ι) : (f.comp g).submodulePreimage Z' = g.submodulePreimage (f.submodulePreimage Z') := by ext; simp [mem_preact]

theorem len_preact (w : Y ≲ f.submodulePreimage Z' := by within) : len Y (f.submodulePreimage Z') = len (f.act Y) Z' := by
  have k : f.submodulePreimage Z' ⊔ sub f.ker = f.submodulePreimage Z' := sup_eq_left.2 (by simpa using preact_mono f (bot_le (a := Z')) |>.trans' (by simp [Lin.Map.submodulePreimage]))
  rw [← k, ← len_act_act _ _ _ (k.symm ▸ w)]; apply len_congr_right
  ext; simp only [Lin.Sub.mem_inf, mem_act, mem_preact]; grind

theorem preact_sup_act : f.submodulePreimage (Z' ⊔ f.act Y) = f.submodulePreimage Z' ⊔ Y := by
  ext x; simp only [mem_preact, Lin.Sub.mem_sup, mem_act]
  exact ⟨by rintro ⟨z, m, _, ⟨y, n, rfl⟩, e⟩; exact ⟨x - y, by simpa [← e], y, n, by simp⟩, by rintro ⟨z, m, y, n, rfl⟩; exact ⟨_, m, _, ⟨y, n, rfl⟩, by simp⟩⟩

theorem gens_preact : gens Y (f.submodulePreimage Z') = gens (f.act Y) Z' := gens_eq_of_len fun t _ => by
  rw [← act_twist, ← len_preact (preact_sup_act (f := f) ▸ ⟨t, le_sup_right⟩), preact_sup_act]

def Shorter (Y Z : K.Mod ι) (Y' Z' : K.Mod κ) : Prop := len Y Z ≤ len Y' Z' ∧ gens Y Z ≤ gens Y' Z'

theorem len_add_le (x : X ≤ Y) (z : X ≤ Z) {Z' : K.Mod ι} (l : Z' ≤ Z) [Bounded Y] [Full Z'] : len Y Z + len X Z' ≤ len Y Z' := by
  rw [len_eq_of_le_right Y l]; gcongr; exact le_inf x z

theorem tendsto_len_preact {f : α → K.Map ι κ} {g : α → K.Res.Map ι κ} (h : ∀ a, red (f a).graph = (g a).graph) (l : Y ≤ ball 0) (Z : α → K.Mod κ) :
    Tendsto (fun θ => len Y (s.inf fun a => (f a).submodulePreimage (Z a ⊔ ball θ)) / θ) (𝓝[>] 0) (𝓝 (exc (fib Y) (s.inf fun a => (g a).preimage (fib (Z a))))) := by
  have v : red (Lin.Map.tuple fun a : s => f a).graph = (Lin.Map.tuple fun a : s => g a).graph := eq_of_le_of_rk_le (fun x m => by
    rw [Lin.Map.graph_tuple] at m ⊢; refine Lin.Sub.mem_inter.2 fun a => ?_
    exact h a ▸ red.toLax.comap_le _ _ (red.toLax.mono (fun _ m => Lin.Sub.mem_inter.1 m a) m)) (by simp [Spec.rk_eq])
  have b := act_le_ball v l
  convert tendsto_len_sup_div b (.pi fun a : s => Z a) using 3 with θ
  · rw [← len_preact ⟨θ, act_le_iff.1 (le_sup_of_le_right (by rw [act_twist]; grw [b]; simp))⟩, ← pi_ball, ← Lin.Sub.pi_sup]
    congr 1; ext; simp [mem_preact]
  rw [fib_act v l, excess_image₂, ← lead_zero (.pi _), lead_pi]; congr 1; ext; simp

end RankTwoForms.Component.JetRanks
