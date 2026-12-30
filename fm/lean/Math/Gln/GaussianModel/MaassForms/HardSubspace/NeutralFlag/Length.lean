import Gln.GaussianModel.Foundations.Cube.Centre.LocalLength
import Gln.GaussianModel.MaassForms.HardSubspace.NeutralFlag.ShortLattices

noncomputable section
namespace Maass.HardSubspace₂.View
open Filter Topology Matrix GaussianFoundations.Cost GaussianFoundations.Cube.CubeVolumes GaussianFoundations.Cube.Space GaussianFoundations.Cube.Space.Order Maass.HardSubspace₂.View.Lat
open GaussianFoundations.Cube (Full)

variable {K A s P : Type} [Field K] [Ring A] [Fintype s] [DecidableEq s] [Fintype P] {Φ : Coeffs K A} {T : Letters s} {v : P → AbsoluteValue K ℝ} {D : ℝ}
  {ι ι' ι'' ι₃ κ κ' : Type} [Fintype ι] [Fintype ι'] [Fintype ι''] [Fintype ι₃] [Fintype κ] [Fintype κ'] {G : Given Φ T v D}

variable {m : Matrix ι κ (Entry A s)} {n : Matrix ι' κ (Entry A s)}

theorem Lat.shift_mem {X : Lat G} {ω x} {a b : ℝ} (h : pi A s a • x ∈ X.on ω) (l : a ≤ b) : pi A s b • x ∈ X.on ω := by
  rw [← neg_neg a] at h; rw [← neg_neg b]; exact mem_tw.1 (tw_anti X (neg_le_neg l) ω (mem_tw.2 h))

namespace Model
variable (ω : Model G) {X X' : κ → Lat G} {Y Y' : Lat G}

def len (m : Matrix ι κ (Entry A s)) (X : κ → Lat G) (Y : Lat G) : ℝ :=
  ω.measure.vol ((sum X ω.spot).map (act m) ⊔ sum (fun _ => Y) ω.spot) - ω.measure.vol (sum (fun _ : ι => Y) ω.spot)

def kept (m : Matrix ι κ (Entry A s)) (X : κ → Lat G) (Y : Lat G) := sum X ω.spot ⊓ (sum (fun _ => Y) ω.spot).comap (act m)

@[simp] theorem mem_kept {x} : x ∈ ω.kept m X Y ↔ (∀ k, x k ∈ (X k).on ω.spot) ∧ ∀ i, act m x i ∈ Y.on ω.spot := by simp [kept]

theorem isLat_kept (m : Matrix ι κ (Entry A s)) : ω.spot.order.IsLat (ω.kept m X Y) := (isLat ..).pull (isLat ..) (ω.spot.clear m)

theorem len_eq (m : Matrix ι κ (Entry A s)) : ω.len m X Y = ω.measure.vol (sum X ω.spot) - ω.measure.vol (ω.kept m X Y) := by
  unfold len kept; linarith [ω.measure.vol_exact (isLat X _) (isLat (fun _ => Y) _) m (ω.isLat_kept m).thick]

theorem len_nonneg : 0 ≤ ω.len m X Y := sub_nonneg.2 (ω.measure.vol_mono (isLat ..) ((isLat ..).push (isLat ..) m) le_sup_right)

theorem len_mono (m : Matrix ι κ (Entry A s)) (n : Matrix ι' κ (Entry A s)) (l : ω.kept n X Y ≤ ω.kept m X Y) : ω.len m X Y ≤ ω.len n X Y := by
  rw [ω.len_eq m, ω.len_eq n]; exact sub_le_sub_left (ω.measure.vol_mono (ω.isLat_kept n) (ω.isLat_kept m) l) _

theorem len_submod (m : Matrix ι κ (Entry A s)) (m' : Matrix ι'' κ (Entry A s)) (n : Matrix ι' κ (Entry A s)) :
    ω.len (fromRows m (fromRows m' n)) X Y + ω.len n X Y ≤ ω.len (fromRows m n) X Y + ω.len (fromRows m' n) X Y := by
  have a := ω.isLat_kept (X := X) (Y := Y) (m.fromRows n); have b := ω.isLat_kept (X := X) (Y := Y) (m'.fromRows n)
  rw [ω.len_eq (m.fromRows (m'.fromRows n)), ω.len_eq n, ω.len_eq (m.fromRows n), ω.len_eq (m'.fromRows n)]
  linarith [ω.measure.vol_modular a b,
    ω.measure.vol_mono (a.sup b) (ω.isLat_kept (X := X) (Y := Y) n) (sup_le (fun x => by simp +contextual) fun x => by simp +contextual),
    ω.measure.vol_mono (a.inf b) (ω.isLat_kept (X := X) (Y := Y) (m.fromRows (m'.fromRows n))) fun x => by simp +contextual]

theorem len_sub_le {X' : κ' → Lat G} (m : Matrix ι κ (Entry A s)) (n : Matrix ι' κ (Entry A s)) (m' : Matrix ι'' κ' (Entry A s))
    (n' : Matrix ι₃ κ' (Entry A s)) (a : Matrix κ κ' (Entry A s)) (l : ω.kept m X Y ≤ ω.kept n X Y)
    (h : ∀ x ∈ ω.kept n' X' Y, act a x ∈ ω.kept n X Y ∧ (act a x ∈ ω.kept m X Y → x ∈ ω.kept m' X' Y)) :
    ω.len m' X' Y - ω.len n' X' Y ≤ ω.len m X Y - ω.len n X Y := by
  have p := ω.isLat_kept (X := X') (Y := Y) n'; have q := ω.isLat_kept (X := X) (Y := Y) m
  have r := p.pull q (ω.spot.clear a)
  rw [ω.len_eq m, ω.len_eq n, ω.len_eq m', ω.len_eq n']
  linarith [ω.measure.vol_exact p q a r.thick, ω.measure.vol_mono r (ω.isLat_kept m') fun x hx => (h x hx.1).2 hx.2,
    ω.measure.vol_mono (p.push q a) (ω.isLat_kept n) (sup_le (AddSubgroup.map_le_iff_le_comap.2 fun x hx => (h x hx).1) l)]

theorem len_shift_le [DecidableEq κ] (h : ∀ k, X k ≤ Y) {b : ℝ} (hb : 0 ≤ b) :
    ω.len (pi A s (-b) • (1 : Matrix κ κ (Entry A s))) X Y ≤ Fintype.card κ * b := by
  have l := le_tw Y (neg_nonpos.2 hb)
  refine sub_le_iff_le_add'.2 ((ω.measure.vol_mono ((isLat ..).push (isLat ..) _) (isLat (fun _ => tw (-b) Y) _) ?_).trans ?_)
  · rw [← box_mulBy, ← box_sup]
    exact fun x hx => mem_box.2 fun k => sup_le (tw_mono le_rfl (h k)) l ω.spot (mem_box.1 hx k)
  · rw [vol_sum ω (Y := fun _ => Y) fun _ => l]; simp [mul_add]

theorem convex_len (m : Matrix ι κ (Entry A s)) : ConvexOn ℝ .univ fun b => ω.len (pi A s (-b) • m) X Y := by
  classical
  have k {a b : ℝ} (l : a ≤ b) : ω.kept (pi A s (-b) • m) X Y ≤ ω.kept (pi A s (-a) • m) X Y := fun x => by
    simp only [mem_kept, act_smul, Pi.smul_apply]; exact .imp_right fun h i => shift_mem (h i) (neg_le_neg l)
  refine convex_of_increments (fun a b l => ω.len_mono (pi A s _ • m) (pi A s _ • m) (k l)) fun a b e l he => ?_
  refine ω.len_sub_le (pi A s _ • m) (pi A s _ • m) (pi A s _ • m) (pi A s _ • m) (pi A s (b - a) • 1) (k (by linarith)) fun x => ?_
  simp only [mem_kept, act_smul, act_one, act_central fun x => (shift_comm (A := Matrix s s A) (s := Empty) (b - a) x).symm, Pi.smul_apply, smul_smul, ← shift_add]
  exact fun h => ⟨⟨fun k => shift_mem (a := 0) (by simpa using h.1 k) (by linarith), fun i => shift_mem (h.2 i) (by linarith)⟩,
    fun g => ⟨h.1, fun i => shift_mem (g.2 i) (by linarith)⟩⟩

theorem len_sub (m : Matrix ι κ (Entry A s)) (X X' : κ → Lat G) (Y Y' : Lat G) :
    ω.len m X Y - ω.len m X' Y' ≤ ∑ k, ex (X k) (X' k) + ∑ _ : ι, ex Y' Y := by
  have h1 := ω.measure.vol_mono (ω.isLat_kept (X := X ⊓ X') (Y := Y' ⊓ Y) m) (ω.isLat_kept (X := X) (Y := Y) m) fun x => by simp +contextual
  have h2 := ω.measure.vol_mono ((isLat (X ⊓ X') ω.spot).push (isLat (fun _ => Y' ⊓ Y) _) m) ((isLat X' _).push (isLat (fun _ => Y') _) m)
    (sup_le_sup (AddSubgroup.map_mono fun x => by simp +contextual) fun x => by simp +contextual)
  have h3 := ω.len_eq (X := X ⊓ X') (Y := Y' ⊓ Y) m
  have h4 := vol_sum ω (inf_le_left : X ⊓ X' ≤ X)
  have h5 := vol_sum ω (X := fun _ : ι => Y') (Y := fun _ => Y' ⊓ Y) fun _ => inf_le_left
  rw [ω.len_eq m]; simp only [len, ex_eq, Pi.inf_apply] at *; linarith

theorem abs_len_sub (m : Matrix ι κ (Entry A s)) (X X' : κ → Lat G) (Y Y' : Lat G) :
    |ω.len m X Y - ω.len m X' Y'| ≤ ∑ k, gap (X k) (X' k) + ∑ _ : ι, gap Y Y' := by
  have k := ω.len_sub m
  have p (X X' : κ → Lat G) (Y Y' : Lat G) : 0 ≤ ∑ k, ex (X k) (X' k) + ∑ _ : ι, ex Y' Y :=
    add_nonneg (Finset.sum_nonneg fun _ _ => ex_nonneg ..) (Finset.sum_nonneg fun _ _ => ex_nonneg ..)
  simp only [gap, Finset.sum_add_distrib, abs_le]
  constructor <;> linarith [k X X' Y Y', k X' X Y' Y, p X X' Y Y', p X' X Y' Y]

theorem exists_matrix (m : Matrix ι κ (Entry A s)) (X : κ → Lat G) (Y : Lat G) :
    ∃ (μ ν : Type) (_ : Fintype μ) (_ : Fintype ν) (T : Matrix μ ν (Entry A s)) (c : ℝ), Full T ∧ ∀ ω : Model G, ω.len m X Y = ω.fn T - c := by
  obtain ⟨μ, ν, _, _, p, t, -, ht, h⟩ := def_sum X; obtain ⟨μ', ν', _, _, p', t', -, ht', h'⟩ := def_sum fun _ : ι => Y
  have o (ω : Place Φ T) := open_push (h ω).1 (open_rows.2 ⟨(h' ω).2 ▸ (isLat ..).thick, (h' ω).1⟩) m
  refine ⟨_, _, inferInstance, inferInstance, _, G.vol (fromBlocks t 0 0 t') + (base G).measure.vol (sum (fun _ : ι => Y) (base G).spot),
    (base G).spot.open_iff.1 (o _), fun ω => ?_⟩
  rw [len, ω.vol_short (def_sum fun _ : ι => Y) fun _ => (isLat ..).thick, (h _).2, (h' ω.spot).2, cut_push, Measure.vol_cut _ (o _), sub_sub,
    ← ω.short _ (ω.spot.open_iff.1 (open_rows.1 (o _)).2.open) (by simp [ht, ht'])]; rfl

def Len (m : Matrix ι κ (Entry A s)) (X : κ → Lim (Lat G)) (Y : Lim (Lat G)) : ℝ :=
  limUnder 𝒩 fun n => ω.len m (fun k => (X k).1 n) (Y.1 n)

theorem vanishes (ι : Type) [Fintype ι] (X : κ → Lim (Lat G)) (Y : Lim (Lat G)) :
    Vanishes fun n m => ∑ k, gap ((X k).1 n) ((X k).1 m) + ∑ _ : ι, gap (Y.1 n) (Y.1 m) := by
  have k {κ : Type} [Fintype κ] (X : κ → Lim (Lat G)) : Vanishes fun n m => ∑ k, gap ((X k).1 n) ((X k).1 m) := by
    simpa [Vanishes] using tendsto_finsetSum .univ fun k _ => Lim.cauchy (X k)
  exact (k X).add (k fun _ : ι => Y)

theorem tendsto_len (m : Matrix ι κ (Entry A s)) (X : κ → Lim (Lat G)) (Y : Lim (Lat G)) :
    Tendsto (fun n => ω.len m (fun k => (X k).1 n) (Y.1 n)) 𝒩 (𝓝 (ω.Len m X Y)) :=
  (vanishes ι X Y).tendsto fun _ _ => ω.abs_len_sub m ..

theorem uniform (m : Matrix ι κ (Entry A s)) (X : κ → Lim (Lat G)) (Y : Lim (Lat G)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ X' Y', ∀ ω : Model G, |ω.len m X' Y' - ω.Len m X Y| ≤ δ := by
  obtain ⟨n, hn⟩ := ((vanishes ι X Y).small hδ).exists
  exact ⟨fun k => (X k).1 n, Y.1 n, fun ω => le_of_tendsto ((ω.tendsto_len m X Y).const_sub _).abs (hn.mono fun _ l => (ω.abs_len_sub m ..).trans l.le)⟩

theorem convex_Len (m : Matrix ι κ (Entry A s)) (X : κ → Lim (Lat G)) (Y : Lim (Lat G)) : ConvexOn ℝ .univ fun b => ω.Len (pi A s (-b) • m) X Y :=
  ⟨convex_univ, fun _ hx _ hy a b ha hb e => le_of_tendsto_of_tendsto' (ω.tendsto_len (pi A s _ • m) X Y)
    (((ω.tendsto_len (pi A s _ • m) X Y).const_smul a).add ((ω.tendsto_len (pi A s _ • m) X Y).const_smul b)) fun _ => (ω.convex_len m).2 hx hy ha hb e⟩

variable (hc : Φ.Covers v)

variable (G) in
def place : Option P → ℕ → Model G
  | none, _ => base G
  | some p, k => ⟨v p, eps k, hc.bounded p, eps_pos k, G.volAt p _, G.isVolumeAt p _ (eps_pos k), fun m => G.short m p _ (eps_pos k)⟩

theorem len_defect (k : ℕ) (m : Matrix ι κ (Entry A s)) (X : κ → Lat G) (Y : Lat G) :
    ∑ p, ((base G).len m X Y - (place G hc (some p) k).len m X Y) ≤ 0 := by
  obtain ⟨_, _, _, _, T, c, f, e⟩ := exists_matrix m X Y
  simp only [e]; simpa [base, place] using G.le_mean T _ (eps_pos k) f

theorem tendsto_Len (p : Option P) (m : Matrix ι κ (Entry A s)) (X : κ → Lim (Lat G)) (Y : Lim (Lat G)) :
    Tendsto (fun k => (place G hc p k).Len m X Y) 𝒩 (𝓝 ((base G).Len m X Y)) := by
  obtain _ | p := p; · exact tendsto_const_nhds
  refine Metric.tendsto_nhds.2 fun δ hδ => ?_
  obtain ⟨X', Y', u⟩ := uniform m X Y (δ := δ / 3) (by positivity)
  obtain ⟨_, _, _, _, T, c, f, e⟩ := exists_matrix m X' Y'
  filter_upwards [Metric.tendsto_nhds.1 ((G.tendsto T p f).comp (tendsto_eps one_pos)) (δ / 3) (by positivity)] with k l
  have h1 := u (base G); have h2 := u (place G hc (some p) k)
  replace l : |(place G hc (some p) k).fn T - (base G).fn T| < δ / 3 := by simpa [place, base, Real.dist_eq] using l
  rw [e, abs_le] at h1 h2; rw [abs_lt] at l; rw [Real.dist_eq, abs_lt]; constructor <;> linarith

end Model
end Maass.HardSubspace₂.View
