import Mazesoba.Storage.BitmapRead

/-! One stored bitmap per side. The cell rows contain the nonempty
offsets of the shared array in ascending order. -/

namespace Mazesoba.Storage.Dense

def Tracks (p : Policy) (xs : Rows) (a : Bitmap.Image) :=
  a.Valid (Bitmap.depth p.width) (Bitmap.marked (support p xs))

variable {p : Policy} {xs : Rows} {a : Bitmap.Image} {w : Width} {x : Row}

theorem Tracks.ordered (t : Tracks p xs a) (d : Side) :
    a.Valid (Bitmap.depth p.width) (Bitmap.marked (bits p d xs)) := by
  have eq : Bitmap.marked (bits p d xs) = Bitmap.marked (support p xs) := by
    apply Bitmap.same_support
    intro k
    simp only [bits, support, List.mem_map, Rows.visit_mem]
  rwa [eq]

def readBest (p : Policy) (a : Bitmap.Image) (d : Side) (xs : Rows) :=
  get p xs (a.best d p.width)

def readNext (p : Policy) (a : Bitmap.Image) (d : Side) (x : Row) (xs : Rows) :=
  get p xs (a.pop d p.width (bit p x))

def readAll (p : Policy) (a : Bitmap.Image) (d : Side) (xs : Rows) :=
  (a.visit d (Bitmap.depth p.width) 0).mapM (fun i => Rows.find (p.start + i) xs)

theorem read_best (t : Tracks p xs a) (d : Side) : readBest p a d xs = best p d xs := by
  rw [readBest, Bitmap.Image.best_ok (t.ordered d)]
  rfl

theorem read_next (t : Tracks p xs a) (d : Side) (x : Row) :
    readNext p a d x xs = pop p d x xs := by
  rw [readNext, Bitmap.Image.pop_ok (t.ordered d)]
  rfl

theorem read_all (t : Tracks p xs a) (h : OK p w xs) (d : Side) :
    readAll p a d xs = visit p d xs := by
  rw [readAll, Bitmap.Image.visit_ok (t.ordered d) d h.bounded]
  rfl

def add (p : Policy) (a : Bitmap.Image) (x : Row) (xs : Rows) :=
  if x.key ∈ Rows.keys xs then a else a.change p.width true (bit p x)

theorem Tracks.add (t : Tracks p xs a) (h : OK p w xs) (zone : p.zone x.key = .dense) :
    Tracks p (Sparse.write x xs) (Dense.add p a x xs) := by
  rw [Sparse.write, Dense.add]
  split
  · exact t
  next fresh =>
    have changed := Bitmap.Image.change_ok t true (bit p x)
    rwa [insert_bit fresh zone h] at changed

theorem Tracks.remove (t : Tracks p xs a) (h : OK p w xs) (live : x ∈ xs) :
    Tracks p (Rows.erase x.key xs) (a.change p.width false (bit p x)) := by
  have changed := Bitmap.Image.change_ok t false (bit p x)
  rwa [erase_bit h live] at changed

end Mazesoba.Storage.Dense
