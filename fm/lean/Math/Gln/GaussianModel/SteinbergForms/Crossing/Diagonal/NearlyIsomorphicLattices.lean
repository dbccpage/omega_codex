import Gln.GaussianModel.SteinbergForms.Crossing.Depth.DeepLattice
import Gln.GaussianModel.SteinbergForms.Crossing.Diagonal.ApproximateInclusions

noncomputable section
namespace SteinbergForms.Crossing.Diagonal
open GaussianFoundations Maass RankTwoForms ValuedField Finset Lin.Sub Lifting

variable {K : Lin} [Tensor K] [ValuedField K] {ι κ J : Type} [Finite ι] [Finite κ] {n : ℕ} {e f : ℝ × ℝ} {θ r : ℝ}

abbrev SideOperator (K : Lin) := K.Map Unit Unit

abbrev size (θ : ℝ) (X : K.Mod ι) : ℝ := len X (twist θ X)

def hom (θ : ℝ) (d : K.Map ι ι) (X : K.Mod ι) : ℝ := size θ X - 2 * len (d.act X) (twist θ X)

theorem size_eq {X Y : K.Mod ι} (l : Y ≤ X) : size θ X = out θ X Y + len Y (twist θ X) := len_eq_of_le_left l _

theorem abs_hom_sub_le {d : K.Map ι ι} {d' : K.Map κ κ} {π : K.Map ι κ} {G X} (c : π.comp d = d'.comp π) (g : d.act G ≤ G) (x : d'.act X ≤ X) (l : π.act G ≤ X) :
    |hom θ d G - hom θ d' X| ≤ size θ G - size θ X + 2 * out θ X (π.act G) := by
  have w {Y} (h : Y ≤ X) := h.trans_within (within_twist θ X)
  have v {Y} (h : Y ≤ G) := h.trans_within (within_twist θ G)
  have k : twist θ G ≤ π.submodulePreimage (twist θ X) := act_le_iff.1 (by grw [act_twist, l])
  have split {Y} (h : Y ≤ G) := len_act_eq π Y (w ((act_mono π h).trans l)) ▸ len_eq_of_le_right Y k (v h)
  have a := split g
  rw [← act_comp, c, act_comp] at a
  have b := len_eq_of_le_left (act_mono d' l) (twist θ X) (w x)
  have u := (within_twist θ X).trans_le (le_sup_right (a := π.act G))
  have y := (len_mono_right (d'.act X) (show d'.act (π.act G ⊔ twist θ X) ≤ d'.act (π.act G) ⊔ twist θ X by grw [act_sup, act_twist, x]) (u.act _)).trans (len_act_le _ _ _ u)
  have z := len_mono_left (inf_le_inf_right (π.submodulePreimage (twist θ X)) g) (twist θ G) (v inf_le_left)
  have p := len_nonneg (d.act G ⊓ π.submodulePreimage (twist θ X)) (twist θ G)
  have q := len_nonneg (d'.act X) (d'.act (π.act G) ⊔ twist θ X)
  rw [hom, hom, abs_le]; constructor <;> linarith only [a, b, y, z, p, q, split le_rfl, size_eq (θ := θ) l]

def kos (x : Fin n → K.Map ι ι) : K.Map (Σ _ : Finset (Fin n), ι) (Σ _ : Finset (Fin n), ι) :=
  blockMap fun I (S : Finset (Fin n)) => ∑ i : S, if S.erase i = I then (-1 : ℤ) ^ #(S.filter (· < i.1)) • x i else 0

def koszul (θ : ℝ) (x : Fin n → K.Map ι ι) (X : Finset (Fin n) → K.Mod ι) : ℝ := hom θ (kos x) (.sigma X)

theorem kos_le {x : Fin n → K.Map ι ι} {X : Finset (Fin n) → K.Mod ι} (h : ∀ S, ∀ i ∈ S, (x i).act (X (S.erase i)) ≤ X S) : (kos x).act (.sigma X) ≤ .sigma X := by
  have k {a : Finset (Fin n) → Finset (Fin n) → K.Map ι ι} (h : ∀ I S, (a I S).act (X I) ≤ X S) : (blockMap a).act (.sigma X) ≤ .sigma X := by
    refine act_le_iff.2 fun v m => (mem_preact _).2 (Lin.Sub.mem_sigma.2 fun S => ?_)
    convert sum_mem (t := univ) fun I _ => h I S ((mem_act _).2 ⟨_, Lin.Sub.mem_sigma.1 m I, rfl⟩)
    simp [onMap_blockMap]
  refine k fun I S => sum_induction _ (fun a : K.Map ι ι => a.act (X I) ≤ X S) (fun a b p q => (act_add_le ..).trans (sup_le p q)) (by simp) fun i _ => ?_
  split; swap; simp
  subst I; obtain e | e := neg_one_pow_eq_or ℤ #(S.filter (· < i.1)) <;> simpa only [e, neg_smul, one_smul, act_neg] using h S i i.2

theorem abs_koszul_sub_le {x : Fin n → K.Map ι ι} {y : Fin n → K.Map κ κ} {π : K.Map ι κ} {G X} (c : ∀ i v, π (x i v) = y i (π v))
    (g : ∀ S : Finset _, ∀ i ∈ S, (x i).act (G (S.erase i)) ≤ G S) (h : ∀ S : Finset _, ∀ i ∈ S, (y i).act (X (S.erase i)) ≤ X S) (l : ∀ S, π.act (G S) ≤ X S) :
    |koszul θ x G - koszul θ y X| ≤ ∑ S, (size θ (G S) - size θ (X S) + 2 * out θ (X S) (π.act (G S))) := by
  let P : K.Map (Σ _ : Finset (Fin n), ι) (Σ _ : Finset (Fin n), κ) := blockMap fun I S => if I = S then π else 0
  have app {L : Lin} (π : L.Map ι κ) (v) : blockMap (fun I S : Finset (Fin n) => if I = S then π else 0) v = fun p => π (v ⟨p.1, ·⟩) p.2 := by
    ext ⟨S, i⟩; rw [blockMap_apply, sum_eq_single S] <;> simp +contextual
  have e : P.act (.sigma G) = .sigma fun S => π.act (G S) := by
    ext v; simp only [mem_act, Lin.Sub.mem_sigma, P, onMap_blockMap, apply_ite sub.onMap, Hom.onMap_zero, app]
    exact ⟨by rintro ⟨u, m, rfl⟩ S; exact ⟨_, m S, rfl⟩, fun m => by choose u m e using m; exact ⟨fun p => u p.1 p.2, m, funext fun p => congr($(e p.1) p.2)⟩⟩
  have k := abs_hom_sub_le (θ := θ) (π := P) (d := kos x) (d' := kos y) (by
    have k {ι : Type} [Finite ι] (x : Fin n → K.Map ι ι) (v S) : (kos x v ⟨S, ·⟩) =
        ∑ I, ∑ i : S, (if S.erase i = I then (-1 : ℤ) ^ #(S.filter (· < i.1)) • x i else 0) (v ⟨I, ·⟩) := by
      ext; simp only [kos, blockMap_apply, Finset.sum_apply, Lin.Map.sum_apply]
    ext v ⟨S, i⟩
    simp only [Lin.Map.comp_apply, P, app]
    suffices π (kos x v ⟨S, ·⟩) = (kos y (fun p => π (v ⟨p.1, ·⟩) p.2) ⟨S, ·⟩) from congrFun this i
    simp only [k, map_sum]; congr! 2
    split; simp only [Lin.Map.zsmul_apply, map_zsmul, c]; simp) (kos_le g) (kos_le h) (e ▸ fun v m => Lin.Sub.mem_sigma.2 fun S => l S (Lin.Sub.mem_sigma.1 m S))
  simp only [size, out, e, hom_sigma, ← sigma_sup] at k
  rwa [len_sigma _ _ fun _ => within_twist .., len_sigma _ _ fun _ => within_twist .., len_sigma _ _ fun _ => (within_twist ..).trans_le le_sup_right, mul_sum,
    ← sum_sub_distrib, ← sum_add_distrib] at k

structure Joins (e : ℝ × ℝ) (Z : K.Sub Unit) (M X : K.Mod Unit) (G : K.Mod (Unit ⊕ Unit)) : Prop where
  le : G ≤ M.prod X
  fst : Near e M (G.map .fst)
  snd : Near e X (G.map .snd)
  fn : Near e (G.relImage ⊥) (sub Z)
  inj : Near e (G.relPreimage ⊥) ⊥
  zero : sub Z ≤ G.relImage ⊥
  core : core X ≤ Z

theorem size_eq_mul (p : 0 ≤ θ) (X : K.Mod ι) : size θ X = θ * freeRk X := len_twist_eq_freeRk X p

namespace Joins
variable {Z Z' Z'' : K.Sub Unit} {M X M' X' M'' X'' : K.Mod Unit} {G G' G'' : K.Mod (Unit ⊕ Unit)} {a b : SideOperator K} (h : Joins e Z M X G)
include h

theorem fst_le : G.map .fst ≤ M := fun _ m => (mem_map_fst.1 m).elim fun _ r => (rel_prod.1 (h.le r)).1

theorem snd_le : G.map .snd ≤ X := fun _ m => (mem_map_snd.1 m).elim fun _ r => (rel_prod.1 (h.le r)).2

theorem sub_le : sub Z ≤ G.map .snd := relImage_top (R := G) ▸ h.zero.trans (relImage_mono le_rfl le_top)

theorem ranks (b : M ≲ ball 0) : freeRk G - freeRk M ∈ Set.Icc (-e.2) e.2 ∧ freeRk G - freeRk X ∈ Set.Icc (-e.2) e.2 := by
  have x := freeRk_exact .fst G; have y := freeRk_exact .snd G
  rw [show G ⊓ _ = .prod ⊥ (G.relImage ⊥) from rel_ext fun _ _ => by simp [Lin.Sub.ker]; grind, freeRk_prod] at x
  rw [show G ⊓ _ = .prod (G.relPreimage ⊥) ⊥ from rel_ext fun _ _ => by simp [Lin.Sub.ker]; grind, freeRk_prod] at y
  have i := h.inj.rk_le; have k := h.fn.rk_le
  have z : freeRk (⊥ : K.Mod Unit) = 0 := by simp [freeRk]
  have u := freeRk_eq (G.map .fst) (h.fst_le.trans_within b)
  have v : freeRk X - freeRk (G.map .snd) = rk (span X) - rk (span (G.map .snd)) := by
    rw [freeRk, freeRk, h.snd_le.within.core_le.antisymm (h.core.trans (le_core_iff.2 h.sub_le))]; ring
  rw [span_sub] at k; rw [span_eq_bot.2 rfl, rk_bot] at i
  have w : freeRk (G.relImage ⊥) ≤ e.2 := by rw [freeRk]; linarith [rk_mono (le_core_iff.2 h.zero)]
  and_intros <;> linarith [freeRk_eq M b, h.fst.rk_le, h.snd.rk_le, rk_mono h.fst_le.within.span_le, rk_mono h.snd_le.within.span_le, freeRk_le (G.relPreimage ⊥),
    freeRk_nonneg (G.relPreimage ⊥), freeRk_nonneg (G.relImage ⊥)]

theorem near_image {H} (l : H ≤ G) : Near e (G.relImage (H.map .fst)) (H.map .snd ⊔ sub Z) := (h.fn.add (H.map .snd)).mono (fun y m => by
  obtain ⟨x, k, r⟩ := mem_relImage.1 m; obtain ⟨z, s⟩ := mem_map_fst.1 k
  exact Lin.Sub.mem_sup.2 ⟨_, mem_relImage.2 ⟨_, by simp, r.sub (l s)⟩, z, mem_map_snd.2 ⟨_, s⟩, by simp⟩) (sup_comm ..).le

theorem near (h' : Joins e Z' M' X' G') (k : Joins e Z'' M'' X'' G'') (p : (a.prod a).act G ≤ G'') (q : (b.prod b).act G' ≤ G'') (t : 0 ≤ θ)
    (x : Near f (a.act M) (twist θ (b.act M'))) : Near (f + (3 : ℝ) • e) (a.act X) (twist θ (b.act X') ⊔ sub Z'') := by
  have u (a : SideOperator K) (G) : ((a.prod a).act G).map .fst = a.act (G.map .fst) ∧ ((a.prod a).act G).map .snd = a.act (G.map .snd) := by
    simp only [← act_ofMat, ← act_comp]; constructor <;> congr 1 <;> ext <;> simp
  have y := k.near_image ((twist_le _ t).trans q)
  rw [← Hom.map_map, ← Hom.map_map, (u ..).1, (u ..).2] at y
  refine (((h.snd.act a).trans (((x.trans ((h'.fst.act b).twist θ)).relImage G'').left ?_)).trans (y.right (by grw [h'.snd_le]))).weaken
  grw [← h.fst_le, ← (u ..).1, ← (u ..).2]
  exact fun y m => (mem_map_snd.1 m).elim fun x r => mem_relImage.2 ⟨x, mem_map_fst.2 ⟨_, r⟩, p r⟩

theorem isometry (k : Joins e Z' M' X' G') (l : G ≤ G') (t : 0 ≤ θ) (i : M ⊓ twist θ M' ≤ twist θ M) : Near ((5 : ℝ) • e) (X ⊓ twist θ X') (twist θ X) := by
  have y := h.near_image (twist_le G t)
  rw [← Hom.map_map, ← Hom.map_map] at y
  have x := ((((k.inj.add (twist θ M')).inf M).right (by rwa [bot_sup_eq])).trans (h.fst.twist θ)).relImage G
  refine (((((k.snd.twist θ).inf X).trans ((h.snd.inf _).left (inf_comm ..).le)).trans (x.left fun y m => ?_)).trans
    (y.right (sup_le (by grw [h.snd_le]) (sub_le_twist.2 (h.sub_le.trans h.snd_le))))).weaken
  rw [Lin.Sub.mem_inf, Hom.map_map, mem_map_snd, mem_map_snd] at m
  obtain ⟨⟨z, s⟩, x, r⟩ := m
  refine mem_relImage.2 ⟨x, Lin.Sub.mem_inf.2 ⟨(rel_prod.1 (h.le r)).1, Lin.Sub.mem_sup.2 ⟨_, mem_relPreimage.2 ⟨y - y, by simp, Rel.sub (l r) (twist_le _ t s)⟩, z, ?_, by simp⟩⟩, r⟩
  exact twist_le_twist le_rfl k.fst_le (by rw [Hom.map_map]; exact mem_map_fst.2 ⟨_, s⟩)

end Joins

theorem koszul_le {Z : _ → K.Sub Unit} {M X : _ → K.Mod Unit} {G : _ → K.Mod (Unit ⊕ Unit)} {x : Fin n → SideOperator K} (h : ∀ S : Finset (Fin n), Joins e (Z S) (M S) (X S) (G S)) (b : ∀ S, M S ≲ ball 0) (u : ∀ S, freeRk (M S) + 2 * e.2 ≤ r) (p : θ ∈ Set.Icc 0 1)
    (s : ∀ S, ∀ i ∈ S, (x i).act (M (S.erase i)) ≤ M S ∧ (x i).act (X (S.erase i)) ≤ X S ∧ ((x i).prod (x i)).act (G (S.erase i)) ≤ G S) :
    koszul θ x X ≤ koszul θ x M + 2 ^ n * (4 * e.1 * r + 6 * e.2) := by
  have one {M : _ → K.Mod Unit} (π : Mat (Unit ⊕ Unit) Unit) (c) (s') (k : ∀ S, (G S).map π ≤ M S ∧ Near e (M S) ((G S).map π) ∧ freeRk (G S) - freeRk (M S) ≤ e.2 ∧ freeRk (M S) ≤ r) :=
    (abs_koszul_sub_le (θ := θ) (π := .ofMat π) (x := fun i => (x i).prod (x i)) (y := x) (G := G) (X := M) c (s · · · |>.2.2) s' (by simpa using (k · |>.1))).trans <|
      sum_le_card_nsmul _ _ (2 * e.1 * r + 3 * e.2) fun S _ => by
        obtain ⟨-, a, b, c⟩ := k S
        have := a.out_le p.1
        rw [← size, size_eq_mul a.1] at this; rw [act_ofMat, size_eq_mul p.1, size_eq_mul p.1]
        linarith [mul_le_mul_of_nonneg_left b p.1, mul_le_mul_of_nonneg_left c a.1, mul_le_of_le_one_left a.pos.2 p.2]
  have a := one .fst (by simp) (s · · · |>.1) fun S => ⟨(h S).fst_le, (h S).fst, ((h S).ranks (b S)).1.2, by linarith [u S, show 0 ≤ e.2 from (h S).fst.pos.2]⟩
  have c := one .snd (by simp) (s · · · |>.2.1) fun S => have k := (h S).ranks (b S); ⟨(h S).snd_le, (h S).snd, k.2.2, by linarith [u S, k.1.2, k.2.1]⟩
  simp only [card_univ, Fintype.card_finset, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, abs_le] at a c
  linarith

end SteinbergForms.Crossing.Diagonal
